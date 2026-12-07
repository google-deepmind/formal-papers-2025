# Semi-abelian by Design: Johnstone Algebras Unifying Implication and Division (`arXiv:2504.19877v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of David Forsman, *Semi-abelian by Design: Johnstone Algebras Unifying Implication and Division* (`arXiv:2504.19877v1`).

## Formalization Notes

Three discrepancies between compiled statements in `main.tex`
(`arXiv:2504.19877v1`) and their true mathematical statements are amended in this formalization,
each with a compiling Lean counterexample on genuine models satisfying all standing hypotheses:

1. **Introduction, line 102 (`\theta_2(x, x) \approx x` vs `\theta_2(x, x) \approx e`)**:
   - *Source text*: In the introductory remark noting that unit-reduction (`e \to x \approx x`) in
     `J` can be replaced by two equations obtained by substituting `y := x` in monotone division, the
     first replacement equation is printed as `\theta_2(x, x) \approx x` alongside `x * e \approx x`.
   - *Mathematical discrepancy*: In every Johnstone algebra, `\theta_2(x, x) = ((x \to x) \to x) \to
     x = (e \to x) \to x = x \to x = e`, so `\theta_2(x, x) \approx x` does not hold in any
     nontrivial Johnstone algebra.
   - *Counterexample & Repair*:
     - Counterexample: `HeytingAsMul.not_forall_johnstoneTheta2_self_eq_self` in
       [`Johnstone.lean`](Papers/arxiv_2504_19877/Johnstone.lean) (using `HeytingAsMul Bool`) and
       `FirstOrder.Language.not_ded_johnstoneTheory_theta2_self_eq_var` in
       [`SemiAbelian.lean`](Papers/arxiv_2504_19877/SemiAbelian.lean).
     - Amended statement: `johnstone_axioms_iff_theta2_mul_one` in
       [`Johnstone.lean`](Papers/arxiv_2504_19877/Johnstone.lean) and
       `FirstOrder.Language.ded_johnstoneTheory_iff_ded_altJohnstoneTheory` in
       [`SemiAbelian.lean`](Papers/arxiv_2504_19877/SemiAbelian.lean), replacing `\theta_2(x, x) \approx x` with
       `\theta_2(x, x) \approx e`.

2. **Section 2, lines 498–504 (Argument order in the Malcev term induced by protomodular terms)**:
   - *Source text*: Given protomodular terms `\theta` and `\theta_1, \ldots, \theta_n` satisfying
     `\theta_i(x, x) \approx t_i` and `\theta(y, \theta_1(x, y), \ldots, \theta_n(x, y)) \approx x`,
     line 498 defines the induced Malcev term as `p(x, y, z):= \theta(x, \theta_1(y, z), \ldots,
     \theta_n(y, z))`, and line 503 writes `p(x, x, y) = \theta(x, \theta_1(x, y), \ldots,
     \theta_n(x, y)) \approx y`.
   - *Mathematical discrepancy*: In `\theta(y, \theta_1(x, y), \ldots, \theta_n(x, y)) \approx x`, the
     first argument of `\theta` must match the *second* argument of `\theta_i`, so matching
     `\theta(x, \ldots)` to `y` requires `\theta_i(z, y)` rather than `\theta_i(y, z)`. On
     Johnstone's own protomodular terms over `(\mathbb{Z}/3\mathbb{Z}, +, -, 0)` (`x \to y := y - x`),
     `\theta(x, \theta_1(y, z), \theta_2(y, z))` evaluates at `(1, 1, 0)` to `2 \neq 0`.
   - *Counterexample & Repair*:
     - Counterexample: `FirstOrder.Language.noGoCounterexample_literal_malcev_zmod3` in
       [`ProtomodularNoGo.lean`](Papers/arxiv_2504_19877/ProtomodularNoGo.lean).
     - Amended statement: `FirstOrder.Language.ProtomodularTerms.malcevTerm` (`\theta(x,
       \theta_1(z, y), \ldots, \theta_n(z, y))`) and
       `FirstOrder.Language.ProtomodularTerms.HoldsSyntactically.isMalcevTerm` in
       [`ProtomodularNoGo.lean`](Papers/arxiv_2504_19877/ProtomodularNoGo.lean).

3. **Section 2, Theorem 2.3(2), line 523 (Discrete partial orders on monotone algebras)**:
   - *Source text*: Theorem 2.3(2) states: "Let `M` be a monotone `T`-algebra and assume that `T`
     is Malcev. Then `M \vDash x \approx y`."
   - *Mathematical discrepancy*: Definition 2.2 (line 511) defines a monotone algebra without
     requiring the partial order `\le` to be non-discrete (or directed). Under the discrete partial
     order (`a \le b \iff a = b`), every `L`-structure on every carrier is a monotone algebra, so any
     nontrivial Malcev algebra provides a counterexample to collapse `M \vDash x \approx y`. As
     reflected in the abstract (line 76), introduction (line 113), proof (line 534), and conclusion
     (line 741), the intended hypothesis is that `\le` is non-discrete (or equivalently, the
     conclusion is that any monotone partial order on `M` is discrete).
   - *Counterexample & Repair*:
     - Counterexample: `FirstOrder.Language.noGoCounterexample_discrete_monotone_zmod2` in
       [`ProtomodularNoGo.lean`](Papers/arxiv_2504_19877/ProtomodularNoGo.lean) (equipping `\mathbb{Z}/2\mathbb{Z}` with
       the group-derived `(2, 2, 0)` Johnstone operations and discrete partial order).
     - Amended statements: `FirstOrder.Language.IsMonotoneStructureOrder.eq_of_le_of_isMalcevTheory`
       (order discreteness), `FirstOrder.Language.not_isMalcevTheory_of_isNonDiscreteMonotoneAlgebra`
       (no-go theorem for non-discrete monotone algebras), and
       `FirstOrder.Language.satisfiesEquation_var_of_isMonotoneStructureOrder_of_isDirected`
       (collapse under a directed monotone order) in
       [`ProtomodularNoGo.lean`](Papers/arxiv_2504_19877/ProtomodularNoGo.lean).

## Source & Attribution

- **Title**: *Semi-abelian by Design: Johnstone Algebras Unifying Implication and Division*
- **Author**: David Forsman (Université catholique de Louvain)
- **Copyright**: Copyright © 2025 David Forsman (retained by the author under the CC BY 4.0 license)
- **Source**: [https://arxiv.org/abs/2504.19877](https://arxiv.org/abs/2504.19877) (`arXiv:2504.19877v1`, submitted April 28, 2025; `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2504_19877.lean`, `Papers/arxiv_2504_19877/*.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of `arXiv:2504.19877v1` into Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

- **Umbrella module**: [`Papers/arxiv_2504_19877.lean`](Papers/arxiv_2504_19877/) (`'Papers.arxiv_2504_19877'`).
- **Source discrepancies**: Three compiled-source discrepancies in `arXiv:2504.19877v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`EquationalOrder.lean`](Papers/arxiv_2504_19877/EquationalOrder.lean) | Section 1 (Defs 1.1–1.8, Thms 1.5, 1.7, 1.9, Cor 1.10; lines 116–363) | `ofSignature`, `IsBalancedTheory`, `Ded`, `IsBalancedTheory.isBalanced_of_ded`, `ModelsTheory`, `TermAlgebra`, `ded_iff_semConsequence`, `DedQuasi`, `dedQuasi_iff_forall_modelsTheory`, `IsEquationalOrder`, `IsSemiDeterminedBy`, `IsDeterminedBy`, `IsStronglyDeterminedBy`, `ded_substSnd2_iff_dedQuasi_of_isStronglyDeterminedBy`, `isEquationalOrder_of_tTheory` |
| [`Defs.lean`](Papers/arxiv_2504_19877/Defs.lean) | Section 1 (Ex 1.3(a)–(d), lattice remark, Thm 1.13; lines 170–227, 385–427) | `impClosure`, `impV`, `impLe`, `GroupAsImp`, `HeytingAsMul`, `LoopAsImp`, `PointedSemilattice`, `LeftQuasigroup`, `LeftLoop`, `LeftLoop.groupOfMulAssoc`, `Hoop`, `Hoop.idempotent_tfae`, `HeytingSemilattice`, `NegIntHoop`, `ImplicativeAlgebra`, `MCAlgebra`, `MBCAlgebra`, `HBCAlgebra`, `HBCKAlgebra`, `HCTAlgebra`, `impClosure_flatten_of_monotone_exchange`, `Lattice.inf_closure_equations`, `Lattice.sup_closure_equations` |
| [`RelativeClosure.lean`](Papers/arxiv_2504_19877/RelativeClosure.lean) | Section 1 (Def 1.11, Rem 1.12, Thm 1.14, Cor 1.15; lines 167, 365–478) | `closureEqRefl`..`closureEqWeakStability`, `IsPreorderTerm`, `IsOrderTerm`, `IsRelativeClosureTerm`, `IsWeakRelativeClosureTerm`, `isBalanced_closureEquations_of_mem_varFinset`, `antisymm_iff_satisfiesEquation_binV_absorb`, `satisfiesEquation_cornish_of_binV_absorb`, `impOneLanguage`, `isRelativeClosureTerm_impClosureTerm`, `mcVariety`..`hctVariety`, `isEquationalVariety_mcClass`..`isEquationalVariety_hctClass`, `MCAlgCat.equivModelCat`..`HBCKAlgCat.equivModelCat` |
| [`ProtomodularNoGo.lean`](Papers/arxiv_2504_19877/ProtomodularNoGo.lean) | Section 2 (Defs 2.1–2.2, Thm 2.3, Ex 2.4; lines 481–594) | `IsPointedBy`, `IsMalcevTerm`, `ProtomodularTerms`, `IsProtomodularTheory`, `IsSemiAbelianTheory`, `ProtomodularTerms.HoldsSyntactically.isMalcevTerm`, `isProtomodularTheory_iff_hasBournTerms`, `Variety.ModelCat.isSemiAbelian_of_isPointedBy_of_isProtomodular`, `IsMonotoneAlgebra`, `IsNonDiscreteMonotoneAlgebra`, `IsPartiallyInflationaryAlgebra`, `IsInflationaryAlgebra`, `IsBalancedTheory.not_isMalcevTheory`, `not_isMalcevTheory_of_isNonDiscreteMonotoneAlgebra`, `IsPartiallyInflationaryAlgebra.satisfiesEquation_var_of_isProtomodularTheory`, `IsInflationaryAlgebra.satisfiesEquation_var_of_isMalcevTheory`, `noGoCounterexample_literal_malcev_zmod3`, `noGoCounterexample_discrete_monotone_zmod2` |
| [`Johnstone.lean`](Papers/arxiv_2504_19877/Johnstone.lean) | Intro line 102, Ex 1.3(e), Def 2.5, Thms 2.6–2.7 (lines 228–241, 595–732) | `johnstoneTheta`, `johnstoneTheta1`, `johnstoneTheta2`, `JohnstoneAlgebra`, `JohnstoneAlgebra.mul_one`, `JohnstoneAlgebra.impLe_antisymm`, `johnstone_axioms_iff_theta2_mul_one`, `HeytingAsMul.not_forall_johnstoneTheta2_self_eq_self`, `JohnstoneAlgebra.monoidOfResid`, `LeftLoop.exists_group_iff_resid`, `JohnstoneAlgebra.partialOrderOfComp`, `LeftLoop.exists_group_iff_comp`, `JohnstoneAlgebra.galoisConnection_mul_himp`, `ResiduatedJohnstoneAlgebra`, `CompositionalJohnstoneAlgebra`, `RBJAlgebra`, `RBCJAlgebra` |
| [`SemiAbelian.lean`](Papers/arxiv_2504_19877/SemiAbelian.lean) | Unified `(*, ⇨, 1)` variety `J`, Thm 2.6, enhanced varieties (lines 102, 228–241, 595–732) | `mulImpOneLanguage`, `johnstoneVariety`, `johnstoneTheory`, `johnstoneProtomodularTerms_holds`, `isSemiAbelianTheory_johnstoneTheory`, `isSemiAbelian_johnstoneVariety_modelCat`, `ded_johnstoneTheory_iff_ded_altJohnstoneTheory`, `residuatedJohnstoneVariety`..`heytingSemilatticeVariety`, `isSemiAbelian_modelCat_of_johnstone_subset`, `ded_monotone_exchange_residuatedJohnstoneVariety`, `JohnstoneAlgCat.equivModelCat` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2504_19877'
```
