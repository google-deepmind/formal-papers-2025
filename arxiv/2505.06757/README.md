# Some Variants of the Periodic Tiling Conjecture (`arXiv:2505.06757v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rachel Greenfeld and Terence Tao, *Some variants of the periodic tiling
conjecture* (`arXiv:2505.06757v1`).

## Source & Attribution

- **Title**: *Some variants of the periodic tiling conjecture*
- **Author(s)**: Rachel Greenfeld, Terence Tao
- **Copyright**: Copyright © 2025 Rachel Greenfeld, Terence Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.06757 (`arXiv:2505.06757`, specifically `arXiv:2505.06757v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, examples,
and open-question formulations in the compiled paper `ptc_variants.tex`
(`arXiv:2505.06757v1`), organized inside `namespace Papers.arxiv_2505_06757` across 15 modules.
All theorems and lemmas in `Papers.arxiv_2505_06757` and its supporting `PaperLib` modules
hold **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom
axioms or unproved external pillars.

Four source statement discrepancies identified during formalization (together with formal
counterexamples and repaired formulations) are documented under `## Formalization Notes` below.
In addition, Question 1.12 (`ptc_variants.tex:318`) contains a minor subscript typographical slip in
the source (`\ell^\infty(\Z^2,\Z)_{\p}` for `\ell^\infty(\Z^d,\Z)_{\p}`), and
`HighDimIntegerPeriodicTilingQuestion` formalizes the intended dimension $d$.

## Formalization Notes

The following four mathematical statement discrepancies were identified in the compiled preprint
`ptc_variants.tex` (`arXiv:2505.06757v1`, Rachel Greenfeld and
Terence Tao, *Some variants of the periodic tiling conjecture*). Each item below includes a formal
compiling counterexample under the paper's standing assumptions and the repaired formulation used in
the Lean 4 formalization.

1. **Pairwise vs. joint $\mathbb{Z}$-linear independence of $W$ in Section 3
   (Theorem 3.2, Definition 3.3, and Theorem 3.4,
   `ptc_variants.tex:438-441, 467-490`)**
   - **Discrepancy**: Theorem 3.2 states that $W_{v_0}$ is a finite set of "linearly independent
     primitive elements of $\mathbb{Z}^d$", and Definition 3.3 and Theorem 3.4 similarly state that
     $W \subset \mathbb{Z}^2$ is a finite set of "linearly independent primitive elements of
     $\mathbb{Z}^2$". In fact, the dilation/averaging proof only ensures that the primitive vectors
     in $W$ are *pairwise* linearly independent (non-parallel). Indeed, in $\mathbb{Z}^2$ any
     three pairwise non-parallel primitive directions are automatically $\mathbb{Z}$-linearly
     dependent, yet indicator structured solutions in $\mathbb{Z}^2$ can genuinely require three
     active directions (as in Section 8.3 Proposition 8.7).
   - **Formal counterexample**:
     `Papers.arxiv_2505_06757.counterexample_joint_linearIndependent_structuredSolution`
     (`Papers/arxiv_2505_06757/DilationStructure.lean`) constructs an explicit indicator equation
     $f * \mathbf{1}_A = 0$ on $\mathbb{Z}^2$ with a genuine `IndicatorStructuredSolution` over
     $W = \{(0, 1), (1, 0), (1, -1)\}$ and proves that for *every* `IndicatorStructuredSolution`
     to that equation, `S.W` fails joint $\mathbb{Z}$-linear independence.
   - **Repair**: Define `IsIndepPrimitiveSet` and `IsPlanarIndepPrimitiveSet` as finite sets of
     primitive vectors that are pairwise linearly independent (`w₁ ∧ w₂ ≠ 0` for distinct planar
     directions), and state `structure_theorem`, `StructuredSolution`, `IndicatorStructuredSolution`,
     and `exists_structuredSolution_rat` with this hypothesis.

2. **Missing right endpoint $x = 2$ in Example 7.3(iv) (`ptc_variants.tex:721-722`)**
   - **Discrepancy**: On the compact interval $[0, 2]$, the paper states that the predicate
     $P(x) : \{x\} < 0.5$ agrees with
     $S_{[0,2]}(x) : ((x \ge 0) \wedge (x < 0.5)) \vee ((x \ge 1) \wedge (x < 1.5))$.
     This omits $x = 2 \in [0, 2]$, where $\{2\} = 0 < 0.5$ holds while $S_{[0,2]}(2)$ is false.
   - **Formal counterexample**:
     `Papers.arxiv_2505_06757.example_7_3_iv_paper_counterexample_at_two`
     (`Papers/arxiv_2505_06757/Rationalization.lean`).
   - **Repair**: `example_7_3_iv_paper_agree_Ico_zero_two` verifies the paper's formula on $[0, 2)$,
     and `example_7_3_iv_agree_Icc_zero_two` proves exact equivalence on $[0, 2]$ for the repaired
     formula $S_{[0,2]}(x) \vee (x = 2)$ (`formula_7_3_iv_Icc_zero_two`).

3. **Stray $- x$ in the summation condition of $T_{w,b}$ in Section 9.3 (`ptc_variants.tex:1167`)**
   - **Discrepancy**: The display defining $T_{w,b}((B_{x_0})_{x_0 \in \Sigma_{\mathrm{c}}})$
     writes the inner summation index condition as $(a - h)w + b w^* - x \in x_0 + q\mathbb{Z}^2$
     (subtracting $x$), whereas the preceding derivation (`ptc_variants.tex:1147`) and the
     compactified slice operator $S'_{w,b,a,x}$ in Section 9.4 (`ptc_variants.tex:1246`) use
     $(a - h)w + b w^* \in x_0 + q\mathbb{Z}^2$. Whenever $x \notin q\mathbb{Z}^2$, subtracting $x$
     shifts the coset $x_0$ and breaks the change-of-variables identity in Section 9.3 relating
     $S_{w,b}$ and $T_{w,b}$.
   - **Formal counterexample**:
     `Papers.arxiv_2505_06757.sec9_3_stray_sub_x_counterexample`
     (`Papers/arxiv_2505_06757/PlanarMultiTiling.lean`) exhibits $q = 2$, $w = (1, 0)$,
     $a = b = h = 0$, $x = (1, 0)$, and $x_0 = (0, 0)$ with
     $(a - h)w + b w^* \in x_0 + q\mathbb{Z}^2$ while
     $(a - h)w + b w^* - x \notin x_0 + q\mathbb{Z}^2$.
   - **Repair**: `T_wb` (`NormalizedIrrationality.lean`) and `S'_wbax` (`PlanarMultiTiling.lean`)
     both use the coset condition $(a - h)w + b w^* \in x_0 + q\mathbb{Z}^2$, matching
     `ptc_variants.tex:1147` and `ptc_variants.tex:1246`.

4. **Torus dimension in Section 9.4 Kronecker density (`ptc_variants.tex:1213-1215, 1256-1260`) and
   stray $\tilde{\Phi}(\overline{\alpha}_{w,x_0,i})$ (`ptc_variants.tex:1204, 1208`)**
   - **Discrepancy**: Section 9.4 asserts that since $\Phi \in \mathrm{Hom}_1(\mathbb{Q}^{d+1},
     \mathbb{R})$ is injective, the values $\Phi(e_0), \dots, \Phi(e_d)$ are $\mathbb{Q}$-linearly
     independent and therefore the orbits
     $((y_1 \Phi(e_i) \bmod 1)_{i=0}^d, (y_2 \Phi(e_i) \bmod 1)_{i=0}^d)$ and
     $(m \Phi(e_i) \bmod 1)_{i=0}^d$ are dense in $(\mathbb{R}/\mathbb{Z})^{d+1} \times
     (\mathbb{R}/\mathbb{Z})^{d+1}$ and $(\mathbb{R}/\mathbb{Z})^{d+1}$ respectively. However,
     every $\Phi \in \mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{R})$ satisfies $\Phi(e_0) = 1$, so
     for all $y \in \mathbb{Z}$ the $i = 0$ coordinate $y \Phi(e_0) = y$ has fractional part
     identically $0$ and is never dense in $\mathbb{R}/\mathbb{Z}$. (In addition,
     `ptc_variants.tex:1204, 1208` writes $\tilde{\Phi}(\overline{\alpha}_{w,x_0,i})$ where the
     integer coordinate coefficient $\overline{\alpha}_{w,x_0,i} \in \mathbb{Z}$ is intended, as
     written in `ptc_variants.tex:1247`.)
   - **Formal counterexample**:
     `Papers.arxiv_2505_06757.sec9_4_torus_zero_coord_counterexample`
     (`Papers/arxiv_2505_06757/PlanarMultiTiling.lean`) proves that for every
     $\Phi \in \mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{R})$ and every $y \in \mathbb{Z}$,
     `Int.fract ((y : ℝ) * Φ.1 (Pi.single 0 1)) = 0` and never equals $1 / 2$.
   - **Repair**: Since $\overline{\alpha}_{w,x_0,0} \in \mathbb{Z}$, the $i = 0$ contribution
     vanishes modulo $1$ when $r_0 = s_0 = p_0 = 0$. Defining `equidArg`, `F_equid`, `Lambda_equid`,
     `sliceArg`, `S'_wbax`, and `Lambda'_wb` on $(\mathbb{R}/\mathbb{Z})^d$ (coordinates
     $i = 1, \dots, d$) and applying `UnitAddTorus.denseRange_nsmul_torusMk_of_isNonResonantModZ`
     to $(\Phi(e_1), \dots, \Phi(e_d))$ (`isNonResonantModZ_Phi`) yields `Phi_mem_Lambda_equid`,
     `Phi_mem_Lambda'_wb`, and Theorem 1.9 (`planar_indicator_periodic_tiling`).

## Module Map

| Module | Source sections / items | Main formalizations |
| :--- | :--- | :--- |
| `Papers.arxiv_2505_06757.Defs` | Sec. 1, Fig. 1.1, Conj. 1.1 | $\ell^\infty(G,R)$, $\ell^\infty(G,R)_{\mathrm{c}}$, $\ell^\infty(G,R)_{\mathrm{p}}$, 17 commuting inclusions (Fig. 1.1), `convLp`, `fourierCoeffChar`, Conjecture 1.1 & Open Question 1.12 bridges |
| `Papers.arxiv_2505_06757.PlanarGeometry` | Sec. 2, Eq. (2.1) | Difference operators $\partial_h$, directional periodicity, wedge product $\wedge$, primitive vectors and $w^*$, Cramér's rule (Eq. (2.1)), `EventuallyDivisible` |
| `Papers.arxiv_2505_06757.ShiftProjection` | Sec. 2, Def. 2.1, Lem. 2.2, Eqs. (2.2)–(2.3) | Fundamental domains and periodic projection (Def. 2.1), periodic extension for composition (Lem. 2.2), $\mathbb{Q}$-retractions $\mathbb{R} \to \mathbb{Q}$ and $\mathbb{C} \to \mathbb{Q}$, generalized limit (Eq. (2.2)) & shift-projection $\pi_v$ (Eq. (2.3)) |
| `Papers.arxiv_2505_06757.ComplexHomogeneous` | Sec. 1, Thm. 1.2, Ex. 1.4 (complex part) | Theorem 1.2 (characterization of nontrivial $f * a = 0$ over $\mathbb{C}$ by $\widehat{f}(\chi) = 0$) and complex solution for $3 \cdot \mathbf{1}_{\{-1,1\}} - 2 \cdot \mathbf{1}_{\{0\}}$ |
| `Papers.arxiv_2505_06757.DilationStructure` | Sec. 3, Prop. 1.7, Lem. 3.1, Thm. 3.2, Def. 3.3, Thm. 3.4 | Dilation lemma (Lem. 3.1), general structure theorem (Thm. 3.2), rank-one periodicity on $\mathbb{Z} \times H$ (Prop. 1.7), `StructuredSolution` / `IndicatorStructuredSolution` (Def. 3.3), $\mathbb{Z}^2$ structure theorem & slicing lemma (Thm. 3.4), and pairwise-vs-joint independence counterexample |
| `Papers.arxiv_2505_06757.Rationalization` | Sec. 7, Prop. 7.1 (Eq. (7.1)), Def. 7.2 (Eq. (7.2)), Ex. 7.3, Prop. 7.4, Rem. 7.5, Prop. 7.6 | Rationalizability of linear systems (Prop. 7.1, Eq. (7.1)), language $\mathcal{L}$ (`LinIneqFormula`, Def. 7.2, Eq. (7.2)), Examples 7.3(i)–(iv), local $\mathcal{L}$-definable rationalizability (Prop. 7.4), Fourier–Motzkin quantifier elimination (Rem. 7.5), `Hom1`, and non-degenerate rationalization (Prop. 7.6, `exists_rat_hom1_nondeg`) |
| `Papers.arxiv_2505_06757.IntegerHomogeneous` | Sec. 4, Thm. 1.3, Ex. 1.4 (integer part), Rem. 1.6 | Theorem 1.3 (equivalence of bounded integer solutions, periodic integer solutions, and finite-order Fourier vanishing for $f * a = 0$), Example 1.4 irrationality/cyclotomic obstruction, Remark 1.6 |
| `Papers.arxiv_2505_06757.VanishingSumFormula` | Sec. 5, Lem. 5.1, Cor. 5.2, Thm. 5.4 | Lemma 5.1 (primorial shift elimination in $\mathbb{Q}/\mathbb{Z}$), Corollary 5.2 (first-order formulas for vanishing sums of roots of unity), Theorem 5.4 (Szmielew decidability for $\mathbb{Q}/\mathbb{Z}$ and $\mathrm{Hom}_0(G, \mathbb{Q}/\mathbb{Z})$) |
| `Papers.arxiv_2505_06757.IntegerDecidability` | Sec. 1 & Sec. 5, Cor. 1.5 | Computable reduction and halting decision procedure `decideHomogIntConv` for $f * a = 0$ in $\ell^\infty(G, \mathbb{Z})$ |
| `Papers.arxiv_2505_06757.PlanarIntegerTiling` | Sec. 6, Thm. 1.8, Eqs. (6.1)–(6.5) | Theorem 1.8 (`planar_integer_periodic_tiling`): bounded integer solutions to $f * a = g$ on $\mathbb{Z}^2$ with periodic $g$ imply periodic integer solutions |
| `Papers.arxiv_2505_06757.CleaningRange` | Sec. 8.2, Props. 8.1–8.3, Lem. 8.4 | Proposition 8.1 (range localization to $[0, 1]$), Proposition 8.2 (coset classification), Proposition 8.3 (ergodic refinement), Lemma 8.4 (at most one non-periodic combinatorial direction per coset) |
| `Papers.arxiv_2505_06757.EquidistributedMoments` | Sec. 8.3, Lem. 8.5 | Lemma 8.5 asymptotic first ($1/2$), second ($1/3$), and cross ($1/4$) fractional-part moments via 1D Weyl polynomial equidistribution |
| `Papers.arxiv_2505_06757.CleaningNormalForm` | Sec. 8.3, Cor. 8.6, Prop. 8.7 | Corollary 8.6 (zero or three equidistributed directions) and Proposition 8.7 (normal form for planar indicator structured solutions) |
| `Papers.arxiv_2505_06757.NormalizedIrrationality` | Sec. 9.1–9.3, Prop. 9.1 | Proposition 9.1 (`IrrationalityData`, `exists_irrationalityData`), rationalization ansatz, and combinatorial elimination (`exists_periodic_indicator_of_rat_hom1`) |
| `Papers.arxiv_2505_06757.PlanarMultiTiling` | Sec. 9.4, Sec. 1, Thm. 1.9, Cor. 1.10, Q. 1.11–1.12 | Torus compactification (`Lambda_equid`, `Lambda'_wb`), Kronecker approximation, local $\mathcal{L}$-definability, Theorem 1.9 (`planar_indicator_periodic_tiling`), level-$k$ corollary, Corollary 1.10 (`planar_indicator_tiling_decidable`), Questions 1.11–1.12, Section 9.3–9.4 counterexamples |
| `Papers.arxiv_2505_06757` | — | Root umbrella module re-exporting all 15 submodules |

## Reusable `PaperLib` Foundations

Several paper-independent mathematical foundations developed alongside this formalization reside
in `PaperLib/`:

- `PaperLib.Combinatorics.IntegerTiling.PeriodicTiling` — lattice-periodic functions and sets,
  translational multi-tilings, and canonical `Prop` statements of the Periodic Tiling Conjecture
  and its bounded integer convolution variant.
- `PaperLib.Combinatorics.IntegerTiling.Decidability` — `PlanarConvolutionInput`, Wang
  compactness (`exists_indicator_conv_eq_iff_forall_ball`), RE/co-RE decidability from periodicity,
  and the canonical `PlanarBoundedIntConvDecidableConjecture` (Question 1.11).
- `PaperLib.NumberTheory.Cyclotomic.MinimalVanishingSum` — Mann's structure theorem for minimal
  vanishing sums of roots of unity (`rootsOfUnity.exists_rotation_pow_primorial_eq_one`,
  `rootsOfUnity.exists_shift_nsmul_primorial_eq_zero`).
- `PaperLib.ModelTheory.Algebra.RatModInt` — first-order group theory of $\mathbb{Q}/\mathbb{Z}$
  (`RatModInt`), Szmielew quantifier-free reduction, and effective decidability of sentences over
  $\mathbb{Q}/\mathbb{Z}$.

The formalization also builds directly on existing `PaperLib` and `TauCeti` modules including
`TauCeti.Analysis.Normed.Order.GeneralizedLimit`,
`PaperLib.Dynamics.Torus.KroneckerClosure`,
`PaperLib.Dynamics.Amenable.VariationalDensity`, and
`PaperLib.NumberTheory.Equidistribution.Polynomial`.
