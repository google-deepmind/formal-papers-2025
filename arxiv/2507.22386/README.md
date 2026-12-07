# Rook Sums in the Symmetric Group Algebra (`arXiv:2507.22386`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Darij Grinberg, *"Rook sums in the symmetric group algebra"*
(`arXiv:2507.22386`), proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external megatheorems. All definitions and theorems live
inside `namespace Papers.arxiv_2507_22386`.

## Formalization Notes

Notes on statement discrepancies and parenthetical remarks observed while formalizing Darij
Grinberg, *"Rook sums in the symmetric group algebra"* (`arXiv:2507.22386`, draft July 29, 2025;
single compiled source `rooksn.tex`).

1. **Section 1.5 (`rooksn.tex`, line 1549): prose claim `\kappa_{a,b,c} = 0` for `b > a`.**
   * **Compiled source statement**: In the table of minimal polynomials, line 1549 writes
     "We also note that $\kappa_{a,b,c}=0$ if $c>a$ or $b>a$ or $a+b>n$."
   * **Note**: Unlike `c > a` (`A ∩ B ⊆ A`) and `a + b > n` (`|w(A) ∪ B| = a + b > n` when
     `w(A) ∩ B = ∅`), the condition `b > a` does not force `κ_{A,B} = 0` when `a + b ≤ n`:
     taking `n = 3`, `A = {0}`, `B = {1, 2}` over `ℤ` gives `|A| = 1 < 2 = |B|`,
     `|A| + |B| = 3 ≤ 3`, and the identity permutation satisfies `1(A) ∩ B = ∅`, so
     `(kappa ℤ A B).coeff 1 = 1 ≠ 0` (and similarly `(kappa ℤ B A).coeff 1 = 1 ≠ 0`).
   * **Formalized counterexample**: `Papers.arxiv_2507_22386.counterexample_kappa_b_gt_a`
     in `Papers/arxiv_2507_22386/DFiltration.lean`.

2. **Sections 2.8.2 and 2.9.4 (`rooksn.tex`, lines 5305–5373, 5714–5725, 6549–6557, 6713–6720):
   omitted hypothesis `0 < n ∨ k = 0` in `thm.AnnNnk`, `lem.AnnNnk.2`, `cor.actonNnk`,
   `prop.Nabbaspan`, and `eq.thm.TJ.rep.cor`.**
   * **Compiled source statements**: For arbitrary `k₀ ∈ ℕ`, these five results assert:
     - `thm.AnnNnk` (lines 5305–5313): `T_sign(I_{n - k₀ - 1}) = Ann(N_n^{⊗ k₀})`.
     - `lem.AnnNnk.2` (lines 5358–5373): `T_sign(J_{n - k₀ - 1}) = A · span { ∇_a | a ∈ [n]^{k₀} }`.
     - `cor.actonNnk` (lines 5714–5725): `(ρ_{k₀}(w))_{w ∉ Av_n(n - k₀)}` is a `k`-basis of
       the image of `k[S_n]` in `End_k(N_n^{⊗ k₀})`.
     - `prop.Nabbaspan` (lines 6549–6557):
       `T_sign(J_{n - k₀ - 1}) = span { ∇_{b,a} | a, b ∈ [n]^{k₀} }`.
     - `eq.thm.TJ.rep.cor` (lines 6713–6720): when `n!` is invertible in `k`,
       `span { ∇_{b,a} | a, b ∈ [n]^{k₀} } = A_{λ ⊢ n | λ₁ ≥ n - k₀}`.
   * **Note**: When `n = 0` and `k₀ ≥ 1`, the tuple set `[0]^{k₀}` is empty, so
     `N_0^{⊗ k₀} = 0`, `Ann(N_0^{⊗ k₀}) = k[S_0] = ⊤`, and all `∇_a`/`∇_{b,a}` spans are `⊥`,
     whereas `(n : ℤ) - k₀ - 1 < 0` gives `T_sign(I_{0 - k₀ - 1}) = ⊥` and
     `T_sign(J_{0 - k₀ - 1}) = ⊤` (and `S_0 \ Av_0(-k₀) = S_0` has cardinality `1`, while
     `End_k(0) = 0`). Over `ℚ` (where `0! = 1` is invertible), the right-hand side of
     `eq.thm.TJ.rep.cor` is `A_{μ ⊢ 0 | μ₁ ≥ 0 - k₀} = ⊤ ≠ ⊥`.
   * **Repair and counterexamples**: Adding `0 < n ∨ k₀ = 0` makes all five results hold over every
     commutative ring `k` (`signTwist_idealI_int_eq_repAnn_diagTensorAction`,
     `signTwist_idealJ_int_eq`, `diagTensorActionQuotientAlgEquiv`,
     `diagTensorActionRangeBasis`, `diagTensorActionRangeBasisTwin`,
     `signTwist_idealJ_int_eq_span_tupleNabla` in `Papers/arxiv_2507_22386/TensorAnnihilators.lean`,
     and `span_tupleNabla_eq_idealAU`, `span_tupleNabla_eq_idealAU_int` in
     `Papers/arxiv_2507_22386/SpechtIdeals.lean`). Note that
     when `n = 0` and `k₀ = 0`, `[0]^0` is a singleton, `N_0^{⊗ 0} ≃ k`, and all five statements
     hold. Formalized counterexamples at `(n, k₀) = (0, 1)` are:
     - `counterexample_annNnk_zero` (`TensorAnnihilators.lean`)
     - `counterexample_lem_annNnk2_zero` (`TensorAnnihilators.lean`)
     - `counterexample_actonNnk_zero` (`TensorAnnihilators.lean`)
     - `counterexample_nabbaspan_zero` (`TensorAnnihilators.lean`)
     - `counterexample_tj_rep_cor_zero` (`SpechtIdeals.lean`)

3. **Section 2.9.4 (`rooksn.tex`, line 6670): parenthetical remark in the proof of `thm.TJ.rep`.**
   * **Compiled source remark**: At the start of the proof of `thm.TJ.rep`, line 6670 writes
     "The case `k ≥ n` is left to the reader (both sides are `0`)."
   * **Note**: For `k₀ ≥ n`, the negative-index convention gives `J_{n - k₀ - 1} = 𝒜`, so
     `T_sign(J_{n - k₀ - 1}) = 𝒜 = ⊤`, and every partition `λ ⊢ n` satisfies
     `λ₁ ≥ 0 ≥ n - k₀`, so `𝒜_{λ ⊢ n | λ₁ ≥ n - k₀} = 𝒜 = ⊤` (which equals `0` only if `k` is
     the zero ring). The theorem statement `thm.TJ.rep` itself (lines 6596–6604) holds
     unconditionally for all `k₀ ∈ ℕ`, and is proved in full in
     `Papers.arxiv_2507_22386.map_signTwist_idealJ_int_eq_idealAU` (`SpechtIdeals.lean`).

## Source & Attribution

- **Title**: *Rook sums in the symmetric group algebra*
- **Author(s)**: Darij Grinberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.22386 (`arXiv:2507.22386v1`, draft July 29, 2025; arXiv math.CO 2025-07-30)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, proposition, theorem, and corollary in the
compiled manuscript `rooksn.tex` (sections 1.1–1.6 and 2.1–2.9.4)
is formalized faithfully in `Papers/arxiv_2507_22386/` on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under **standard Lean axioms**. Excluded items in `rooksn.tex` are the
non-mathematical SageMath/experimental minimal-polynomial tables (`§1.5` computational printout),
explicitly open research questions (`quest.*`), `noncompile` remark blocks (`rmk.A/I+J.murphy`),
and minor statement discrepancies corrected and documented in
`## Formalization Notes` (`b > a` prose claim in `§1.5`, the missing `0 < n ∨ k = 0` guard in
`thm.AnnNnk`, `lem.AnnNnk.2`, `cor.actonNnk`, `prop.Nabbaspan`, and `eq.thm.TJ.rep.cor`, and the
`k ≥ n` parenthetical remark in the proof of `thm.TJ.rep`).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2507_22386/Basic.lean) | `§1.1`, `§2.1`, `prop.Nabla.simple`, `prop.row.simple`, `prop.row.rook`, `prop.uNabv`, `prop.wNab-U`, `prop.Nab-UV` | `antipode`, `nabla`, `tildeNabla`, `SetDecomp`, `rowNabla`, `antisymmetrizerOn_*` |
| [`ProductRule.lean`](Papers/arxiv_2507_22386/ProductRule.lean) | `§1.2`, `def.omegaBC`, `lem.Nabla.prod0.*`, `thm.Nabla.prod0` | `omegaBC`, `productFibers`, `nabla_mul_nabla_eq*` |
| [`DFiltration.lean`](Papers/arxiv_2507_22386/DFiltration.lean) | `§1.3–§1.5`, `prop.Fk.*`, `thm.NablaDal.triangular*`, `cor.Nablatil.triangular` | `dFiltration`, `deltaDCk`, `kappa`, `counterexample_kappa_b_gt_a` |
| [`AbstractNablaAlgebra.lean`](Papers/arxiv_2507_22386/AbstractNablaAlgebra.lean) | `§1.6`, `thm.Nabla-alg.ass` | `NablaPair`, `AbstractNabla`, `abstractNabla_mul_assoc`, `instNonUnitalRing` |
| [`AbstractNablaExamples.lean`](Papers/arxiv_2507_22386/AbstractNablaExamples.lean) | `§1.6`, `exa.Nabla-alg.n=2`, `n=1,3` unities | `equivAdjoinRootRing`, `unityTwo`, `unityThree`, `exists_unity_abstractNabla_*` |
| [`IdealsAndAvoidance.lean`](Papers/arxiv_2507_22386/IdealsAndAvoidance.lean) | `§2.2`, `§2.3`, `§2.5`, `prop.IJ.1`, `lem.coeff1-form`, `lem.row.LAnn`, `lem.mod.sub-basis`, `lem.row.IJ=0`, `lem.erdos-szek-var` | `idealI`, `idealJ`, `lAnn`, `rAnn`, `dotForm`, `ortho`, `avInc`, `avDec`, `revPerm` |
| [`QuotientBases.lean`](Papers/arxiv_2507_22386/QuotientBases.lean) | `§2.6`, `lem.lex-less-*`, `lem.row.A/*-span`, `lem.row.*-basis`, `lem.row.*perp`, `thm.row.main` (a,b,e,f) | `permLexLT`, `quotientIdealIBasis`, `quotientIdealJBasis`, `idealI_eq_ortho_idealJ`, `idealJ_eq_ortho_idealI` |
| [`MainBasisTheorem.lean`](Papers/arxiv_2507_22386/MainBasisTheorem.lean) | `§2.4`, `§2.6`, `§2.7`, `lem.maschke.*`, `lem.IxJ.gen`, `thm.row.main` (c,d,g), `cor.Nabla.span`, `cor.row.twin` | `idealIBasis`, `idealJBasis`, `row_main_splitting`, `card_avInc_three_eq_catalan`, `idealIBasisTwin` |
| [`TensorAnnihilators.lean`](Papers/arxiv_2507_22386/TensorAnnihilators.lean) | `§2.8`, `§2.9.4`, `thm.AnnVkn`, `cor.actonVkn`, `thm.AnnNnk`, `cor.actonNnk`, `prop.Nabbaspan` | `repAnn`, `idealJ_eq_repAnn_permTensorAction`, `diagTensorAction`, `tupleNabla`, `counterexample_*_zero` |
| [`SpechtStandardCommRing.lean`](Papers/arxiv_2507_22386/SpechtStandardCommRing.lean) | `§2.9` base-ring Specht theory | `linearIndependent_polytabloid_commRing`, `spechtModuleStandardBasisCommRing`, `spechtModuleCharTwistEquivCommRing` |
| [`ArtinWedderburn.lean`](Papers/arxiv_2507_22386/ArtinWedderburn.lean) | `§2.9.1`, `thm.IJ.rep` isomorphism `AW` | `artinWedderburnHom`, `artinWedderburnHom_bijective`, `artinWedderburnEquiv` |
| [`MurphyBases.lean`](Papers/arxiv_2507_22386/MurphyBases.lean) | `§2.4` `rmk.IJ=murphy`, `§2.9.3` Murphy bases | `Bitableau`, `StdBitableau`, `murphyRowBasis`, `murphyColBasis`, `idealI_sup_map_signTwist_idealJ` |
| [`SchenstedAvoidance.lean`](Papers/arxiv_2507_22386/SchenstedAvoidance.lean) | `§2.9.3`, `thm.num-avoid2` | `KnuthRel`, `robinsonSchensted_reverse_fst`, `card_avInc_inter_avDec` |
| [`SpechtIdeals.lean`](Papers/arxiv_2507_22386/SpechtIdeals.lean) | `§2.9.1–§2.9.2`, `§2.9.4`, `lem.IUJV`, `thm.IJ.rep`, `cor.num-avoid`, `prop.AW.dual-A`, `thm.TJ.rep`, `eq.thm.TJ.rep.cor` | `idealAU`, `idealI_eq_idealAU`, `idealJ_eq_idealAU`, `card_avInc_eq_sum_sq_colLen_le`, `map_signTwist_idealJ_int_eq_idealAU`, `idealAU_rowLen_lt_eq_ortho` |
| [`MixedQuotient.lean`](Papers/arxiv_2507_22386/MixedQuotient.lean) | `§2.9.3`, `thm.A/I+J` | `mkQ_mixedIdeal_span_eq_top`, `quotientMixedIdealBasis`, `quotientMixedIdeal_free`, `finrank_quotientMixedIdeal` |

## Upstream Carriers Reused

- **Mathlib**: `MonoidAlgebra`, `Equiv.Perm`, `YoungDiagram`, `Nat.Partition`, `Module.Basis`, `TwoSidedIdeal`, `NonUnitalSubalgebra`, `OrzechProperty`, `StrongRankCondition`, `catalan`, `Localization.Away`.
- **TauCeti**: `TauCeti.antisymmetrizerOn`, `TauCeti.signTwist`, `TauCeti.signLinearCharacter`, `TauCeti.YoungTableau`, `TauCeti.StandardYoungTableau`, `TauCeti.standardCount`, `TauCeti.spechtModule`, `TauCeti.permTensorAction`, `TauCeti.robinsonSchensted`, `TauCeti.rsk`.
- **PaperLib**: `PaperLib.Combinatorics.Enumerative.Krattenthaler` (`Equiv.Perm.Avoids123`, `Equiv.Perm.card_avoids123_eq_catalan`), `PaperLib.Topology.ContinuousMap.Ideals.Basic` (`NonUnitalAlgEquiv`), `PaperLib.RepresentationTheory.Symmetric.Plancherel` (`YoungDiagram.rskShape`, `YoungDiagram.card_filter_rskShape_eq`).
