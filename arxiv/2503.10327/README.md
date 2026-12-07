# Structure Groupoids of Quiver-Theoretic Yang--Baxter Maps (`arXiv:2503.10327`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete unconditional Lean 4 formalization of Davide Ferri and Youichi Shibukawa,
*Structure groupoids of quiver-theoretic Yang--Baxter maps* (`arXiv:2503.10327`,
Journal of Algebra, DOI `10.1016/j.jalgebra.2025.10.045`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no additional axioms. All paper-specific declarations live inside
`namespace Papers.arxiv_2503_10327` and are re-exported by
[`Papers/arxiv_2503_10327.lean`](Papers/arxiv_2503_10327/).

## Source & Attribution

- **Title**: *Structure groupoids of quiver-theoretic Yang–Baxter maps*
- **Author(s)**: Davide Ferri, Youichi Shibukawa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.10327 (`arXiv:2503.10327v1`); DOI: https://doi.org/10.1016/j.jalgebra.2025.10.045; Journal of Algebra (Rank #77)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Target source**: `main.tex` (`arXiv:2503.10327`).
- **Completeness**: Every compiled definition, construction, lemma, proposition, theorem, corollary,
  example, and supporting remark across Sections 2--7 of the paper is formalized without `sorry`.

## Formalization Notes

None. (Note: the harmless citation typo in the proof of Lemma `iv`/`iv'` at `main.tex:1593`
citing condition `iiia` instead of `iiib` is resolved directly by applying `iiib`.)

## Reusable `PaperLib` Foundations

Paper-independent algebraic, quiver-theoretic, and Garside-theoretic background from Sections 2--3,
5.4, and 7.1 is formalized in reusable universe-polymorphic `PaperLib` modules:

| Module | Topic & Key Contents |
| --- | --- |
| `PaperLib.Algebra.Semiheap.Pointed` | Heaps, pointed heaps, bijections with groups and abelian groups, and categorical equivalence `PointedHeapCat ≌ GrpCat` (§7.1). |
| `PaperLib.Combinatorics.Quiver.Tensor` | Fixed-vertex quiver morphisms `FixedHom`, quiver tensor products `TensorHom`, triple associativity, tensor powers, symmetrization, Schurian and complete quivers (§2.1, §7.1). |
| `PaperLib.CategoryTheory.Garside.Divisibility` | Divisibility, conditional/finite-set right- and left-LCMs, cancellativity, atoms, Noetherianity, homogeneous presentations, `PresentedGroupoid`, enveloping `FreeGroupoid`, and Ore criteria (§2.2--2.4, §2.6). |
| `PaperLib.CategoryTheory.Garside.Family` | Greedy and normal paths, Garside families, LCM/complement closures, perfect Garside families, symmetric normal forms in `FreeGroupoid`, and quadratic isoperimetric inequalities (§2.7, §5.4). |
| `PaperLib.CategoryTheory.Garside.CyclicSystem` | Weak RC-, co-RC-, LC-, and RLC-systems, unit families, unital weak RC-systems, unit completions, and path-star extensions (§3.1--3.2). |
| `PaperLib.CategoryTheory.Garside.Complemented` | Short right-complemented presentations, syntactic right-complement `varthetaStar`, sharp cube/arrow-cube conditions, left-cancellativity, and unique conditional right-LCMs (§2.5). |
| `PaperLib.CategoryTheory.Garside.LeftComplemented` | Opposite duality, short left-complemented presentations, syntactic left-complement `varthetaStarLeft`, right-cancellativity, and unique conditional left-LCMs (§2.5). |
| `PaperLib.CategoryTheory.Garside.StructureCategory` | Unit equivalence congruence on paths and the structure category of a unital weak RC-system (§3.3). |
| `PaperLib.CategoryTheory.Garside.StructureCategoryGarside` | Garside properties of the structure category of a unital weak RC-system, quadratic isoperimetric bound, unit-free presentation under `(eqn:add_cond)`, Noetherianity, and minimal Garside family (§3.4). |
| `PaperLib.CategoryTheory.Garside.RCCalculus` | RC- and LC-calculus operators `omega`, `deltaPath`, `tildeOmega`, `tildeDeltaPath`, permutation invariance, finite-set LCM characterizations, and length bounds (§5.4). |

## Paper Module Map (`Papers/arxiv_2503_10327/`)

| Module | Paper Section | Key Formalized Results |
| --- | --- | --- |
| `GarsideFoundationsRecall.lean` | §2--3, §7.1 | 1-to-1 paper-namespace recall of quiver tensor products, divisibility, conditional LCMs, right-/left-complemented presentations, free, presented, and enveloping groupoids, Ore criteria, Garside families, weak RC/co-RC/LC/RLC systems, unit completions, structure categories `WeakRCStructureCategory`, and pointed heaps. |
| `BraidedQuiver.lean` | §4 | `IsYangBaxterMap`, `isYangBaxterMap_iff_components` (`prop:DYBE-and-I-in-components`), `IsNondegenerate`, `IsInvolutive`, `isInvolutive_iff_components` (`prop:involutivity-in-components`), `StructCat`, `StructGroupoid` (`defin:struct-grp`), and functoriality under `IsIntertwining`. |
| `YBMWeakRC.lean` | §5.1--5.2 | `isWeakRC_ybmStar` (`prop:braided_quivers_are_wRCs`), `isWeakCoRC_ybmBullet` (`prop:braided_quivers_are_w_co-RCs`), `isWeakRLC_ybmStar_ybmLStar` (`prop:weakRLCsystem`), and unit-completion properties (`rem:Ahat-satisfies-add-cond`). |
| `YBMStarPres.lean` | §5.2 | Homogeneous short right-complemented star presentation `ybmStarRel`, sharp arrow-cube condition, and strict equivalence `structCatEquivYBMQuot`. |
| `YBMStructCat.lean` | §5.2 | Unit-completion equivalence `isoStructCat` (`lemma:iso_struct_cat`), generator injectivity, and quadratic isoperimetric rewrite bound. |
| `YBMGarsideStructure.lean` | §5.2 | Theorem `teo:Garside-structure`: quiver embedding, quadratic isoperimetric bound, no nontrivial isomorphisms, left-cancellativity, unique conditional right-LCMs, Noetherianity, atom characterization, and minimal Garside family `ybmGarsideFamily`. |
| `YBMOreAndEnv.lean` | §5.3, §5.5 | Bullet presentation `ybmBulletRel`, `isLeftOre_structCat` (`prop:is-Ore`), faithful embedding and symmetric normal forms in `FreeGroupoid (StructCat σ)`, and natural equivalence `structGroupoidEquivFreeGroupoidStructCat` (`lemma:Gsigma_is_Env`). |
| `YBMGarsideFamily.lean` | §5.4 | Explicit LCM elements `ybmDelta` and `ybmTildeDelta`, homogeneous length `structCatLength`, co-initial description `ybmGarsideFamily_iff_delta` (`prop:Deltas`), `omega_eq_tildeOmega_ybm` (`eq:omega`), and `ybmDelta_eq_ybmTildeDelta`. |
| `YBMGarsidePerfect.lean` | §5.4 | Dual co-terminal description `ybmGarsideFamily_iff_tildeDelta` (`prop:Deltas1`), perfection `isPerfectGarsideFamily_ybmGarsideFamily`, and bounded-length proper-inclusion criterion (`cor:bounded`). |
| `Converse.lean` | §6.1 | Converse presentation hypotheses `IsConversePresentation`, deduced identities `conv_iv`/`conv_iv_op`, `isYangBaxterMap_sigmaOfWeakRC` (`prop:lnd_weakRCs_is_braiding`), cancellation lemmas (`lem:xxxx`, `lem:dualxxxx`, `cor:bab`, `lem:z_star`, `lem:two_ways`), main theorem `structCatEquivOfConverse` (`thm:converse`), and dual `•'` remark. |
| `YBMConverseStruct.lean` | §6.1 | Round-trip verification `isConversePresentation_ybmStarRel` and `converseYBM_ybmStarRel_eq` (final remark of §6.1). |
| `ConverseExamples.lean` | §6.2 | Automatic condition `v` for out-degree `≤ 2` and complete formalizations of Schurian examples `ex:pres_0` (8 vertices), `ex:pres_1` (3 vertices), and `ex:pres_2` (4 vertices). |
| `PrincipalHomogeneous.lean` | §7.1 | Principal homogeneous groupoids `PHGCat`, `IsPreBraiding`, `IsBraiding`, ternary-operation characterization (`prop:ternary-op-and-YBM`, `ternary_operation_bijective`), heap/group bijections (`ternary_operation_and_braiding`, `ternary_operation_and_left_quasigroup`), and categorical equivalences `GrpCat ≌ Heap.PointedHeapCat ≌ PointedBrPHGCat` (`prop:heap_category_equiv`). |
| `PHExamples.lean` | §7.2 | Abelian group PH braided groupoids `abelianGroupPHBraiding`, bounded Garside length `≤ |A|` (`ybmGarsideFamily_abelianGroupPH_ne_top`), explicit `ZMod 3` example (`ex:Z3`), and `Fin n → ZMod 2` family. |
