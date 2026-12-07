# Eigenfunctionals for Positive Operators (`arXiv:2512.10646v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nicolas Monod's paper *"Eigenfunctionals for positive operators"* (`arXiv:2512.10646v5`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Eigenfunctionals for positive operators*
- **Author(s)**: Nicolas Monod
- **Copyright**: Copyright © 2026 Nicolas Monod (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10646 (`arXiv:2512.10646v5`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, main theorems, remarks, and counterexamples in `eigenform_final.tex` (`arXiv:2512.10646v5`) are formalized inside `namespace Papers.arxiv_2512_10646` under standard Lean axioms:

- **Main theorems**:
  - **Theorem A**: existence of a normalized positive eigenfunctional `J` on the orbit ideal `V_{⟨T⟩ v}` with eigenvalue `0 ≤ t ≤ 1` for any positive linear operator `T : V →ₚ[ℝ] V` on a non-singular ordered real vector space `V` and any `v > 0` with order-bounded forward orbit.
  - **Theorem B**: joint positive eigenfunctional `J` on `V_{S v}` with `J(v) = 1` and multiplicative monoid homomorphism `t : S → [0, 1]` (`t : S →* ℝ` with `0 ≤ t T ≤ 1`) for any commutative monoid `S` of positive linear maps with order-bounded `S`-orbit on a non-singular ordered real vector space (plus the subsemigroup variant).
  - **Theorem C**: general ordered vector space criterion assuming a positive linear functional on the orbit span `Span(S v)` that is bounded on `S v` and nonzero on `v`, extended to `V_{S v}` via Kantorovich's extension theorem (`[Jameson, Thm. 1.6.1]`, `[Aliprantis–Tourky, Thm. 1.36]`), proved first for countable commutative monoids/semigroups via Zorn's lemma, properness of `Id + T*` on positive cones, and Choquet's Krein–Milman theorem on chapeaux, and then extended to arbitrary commutative monoids/semigroups via the inverse limit of weak-* compact eigenfunctional sets over countable subsemigroups.
- **Auxiliary convex-geometric and order-theoretic results**:
  - **Lemma 2**: well-cappedness (`PointedCone.IsWellCapped`) of the weak-* dual positive cone of an ordered real vector space order-dominated by finite sums from a countable subset of the positive cone.
  - **Choquet chapeaux & Krein–Milman**: closed-subcone inheritance of well-cappedness, salience of well-capped cones in Hausdorff locally convex spaces, Choquet's extreme-point ray characterization (`PointedCone.IsChapeau.isExtremeRay_of_mem_extremePoints`), and closed convex hull representation by extremal rays.
  - **Order ideals, Kantorovich extension & non-singularity**: explicit finite-sum interval characterization `(*)` of `orderIdeal A`, simultaneous finite domination, majorization of `orderIdeal A` by `Submodule.span ℝ A` and Kantorovich's positive linear extension theorem (`kantorovich_extension`), generating positive cones, proper dual cones, directed unions, and Schaefer's locally convex non-singularity criterion (`Order.isNonsingular_of_locallyConvexSpace`).
- **Counterexamples**:
  - **Remark 1**: necessity of non-singularity (`Lex (ℤ →₀ ℝ)`), non-extension of eigenfunctionals to the ambient space `ℓ^∞(ℤ, ℝ)` (`ℤ →ᵇ ℝ`) for the right shift, and existence of eigenfunctionals on the orbit ideal for every `t ≥ 0`.
  - **Example 1**: the operator `T(δ_n) = δ_0 + (n + 1) δ_{n+1}` on `ℕ →₀ ℝ` with `v = δ_0`, proving `V_{⟨T⟩ δ_0} = ⊤`, the explicit factorial recurrence for candidate eigenfunctionals, non-existence of positive eigenfunctionals for all `t : ℝ`, and the super-exponential recurrence `(T^{n+1} δ_0)(0) = ∑_{p=0}^n (n - p)! (T^p δ_0)(0)` forcing every positive functional nonzero at `δ_0` to be unbounded on the orbit.
  - **Section 2 counterexample without countability (`eigenform_final.tex`, lines 326–327 & 344)**: for `V = L^2[0, 1]` and `A = V^+`, proving `orderIdeal A = ⊤`, Klee's automatic continuity theorem (`[Klee55b, Thm. B]`), and non-existence of extremal rays and failure of well-cappedness in `(V_A^*)^+`.

## Module Organization

| Source Location (`eigenform_final.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 lines 231–233; Section 2 lines 320–323 | `Papers/arxiv_2512_10646/Defs.lean` | `Order.IsNonsingular`, `orderIdeal`, `adjoinOne`, `orbit`, `orbitIdeal`, `monoidOrbit`, `monoidOrbitIdeal`, `semigroupOrbit`, `semigroupOrbitIdeal`, `powersSubmonoid`, `powersSubsemigroup` |
| Section 1 line 231 (`[Schaefer, V.4.1]`) | `Papers/arxiv_2512_10646/NonsingularLocallyConvex.lean` | `Order.isNonsingular_of_locallyConvexSpace`, `Order.isNonsingular_of_isClosed_nonnegCone` |
| Section 2, lines 326–334, 439, 462 | `Papers/arxiv_2512_10646/Chapeau.lean` | `PointedCone.IsExtremeRay`, `PointedCone.IsChapeau`, `PointedCone.IsWellCapped`, `IsWellCapped.of_le_isClosed`, `IsChapeau.isExtremeRay_of_mem_extremePoints`, `IsWellCapped.closure_convexHull_extremeRays`, `IsWellCapped.exists_isExtremeRay` |
| Section 1 lines 231–233; Section 2 lines 320–325, 357–364, 385–387, 486 | `Papers/arxiv_2512_10646/OrderIdeal.lean` | `Order.exists_positiveLinearMap_pos`, `mem_orderIdeal_iff_exists_fin`, `exists_fin_sum_bounds_of_mem_orderIdeal`, `exists_mem_span_le_of_mem_orderIdeal`, `span_nonneg_orderIdeal_eq_top`, `eq_zero_of_dual_nonneg_of_neg_nonneg`, `mem_orderIdeal_iUnion_of_directed`, `restrictOrbitIdeal`, `restrictMonoidOrbitIdeal`, `restrictSemigroupOrbitIdeal`, `monoidOrbitIdeal_powersSubmonoid_eq_orbitIdeal` |
| Section 2 line 385 (`[Jameson, Thm. 1.6.1]`, `[Aliprantis–Tourky, Thm. 1.36]`) | `Papers/arxiv_2512_10646/Kantorovich.lean` | `kantorovich_extension`, `exists_positiveLinearMap_extension_orderIdeal` |
| Section 2, lines 318, 324, 355–360, 387–389, 418, 465, 490 | `Papers/arxiv_2512_10646/WeakAlgDual.lean` | `WeakAlgDual`, `WeakAlgDual.instCompleteSpace`, `WeakAlgDual.isCompact_of_isClosed_of_forall_exists_abs_le`, `WeakAlgDual.exists_tendsto_ultrafilter_of_forall_exists_abs_le`, `WeakAlgDual.dualMap`, `WeakAlgDual.positiveCone`, `WeakAlgDual.eq_zero_of_mem_positiveCone_of_neg_mem` |
| Section 2, lines 337–374 | `Papers/arxiv_2512_10646/ChapeauDual.lean` | `WeakAlgDual.isWellCapped_positiveCone_of_countable_dominating`, `WeakAlgDual.isWellCapped_positiveCone_orderIdeal`, `WeakAlgDual.exists_nondegenerate_isWellCapped_positiveCone_orderIdeal` |
| Section 2, lines 390–453 | `Papers/arxiv_2512_10646/ConeMinimality.lean` | `dualOrbitOp`, `HasDagger`, `hasDagger_of_bddAbove`, `IsInvClosedCone`, `exists_minimal_invClosedCone`, `extremeRay_eigenfunctional` |
| Section 2, lines 474–486, 490 | `Papers/arxiv_2512_10646/EigenfunctionalSet.lean` | `eigenfunctionalSet`, `eigenvalueOf`, `eigenvalueOf_mul`, `isClosed_eigenfunctionalSet`, `isCompact_eigenfunctionalSet` |
| Section 2, lines 382–468 (`\label{thm:multi-KR-bis}`, countable case) | `Papers/arxiv_2512_10646/CountableEigenfunctional.lean` | `nonempty_eigenfunctionalSet_of_countable` |
| Section 1 lines 215–223, 245–252, 265–276; Section 2 lines 474–492 | `Papers/arxiv_2512_10646/Eigenfunctional.lean` | `nonempty_eigenfunctionalSet`, `eigenfunctional_commutative_monoid_of_bddAbove`, `eigenfunctional_commutative_semigroup_of_bddAbove`, `eigenfunctional_commutative_monoid`, `eigenfunctional_commutative_semigroup`, `eigenfunctional_positive_operator` |
| Section 1, Remark 1 (`\label{rem:KR}`, lines 235–241) | `Papers/arxiv_2512_10646/Counterexamples.lean` | `Order.instIsNonsingularBoundedContinuousFunction`, `not_isNonsingular_lexFinsuppInt`, `no_nonzero_positiveLinearMap_lexFinsuppInt`, `orbitBounded_rightShiftLinfInt`, `mem_orbitIdeal_rightShiftLinfInt_iff`, `exists_eigenfunctional_rightShiftLinfInt_of_nonneg`, `no_global_eigenfunctional_rightShiftLinfInt` |
| Section 1, Example 1 (`\label{exam:no-Krein-Rutman}`, lines 282–301) | `Papers/arxiv_2512_10646/ExampleNoKR.lean` | `noKROp`, `orbitIdeal_noKROp_eq_top`, `noKROp_eigenfunctional_closed_form`, `no_eigenfunctional_noKROp`, `noKROp_iterate_zero_recurrence`, `noKROp_not_bddAbove_of_ne_zero` |
| Section 2, lines 326–327, 344 (`[Klee55b, Thm. B]`) | `Papers/arxiv_2512_10646/L2Counterexample.lean` | `no_isExtremeRay_L2Unit_nonneg`, `orderIdeal_nonneg_L2Unit_eq_top`, `continuous_of_positiveLinearMap_L2Unit`, `no_isExtremeRay_weakAlgDual_positiveCone_L2Unit`, `not_isWellCapped_weakAlgDual_positiveCone_L2Unit`, `not_isWellCapped_weakAlgDual_positiveCone_orderIdeal_L2Unit`, `no_isExtremeRay_dualPositiveCone_orderIdeal_L2Unit`, `not_isWellCapped_dualPositiveCone_orderIdeal_L2Unit_of_locallyConvex` |
| Section 1 & Section 2 (non-degenerate witnesses) | `Papers/arxiv_2512_10646/Witnesses.lean` | `witness_eigenfunctional_positive_operator`, `witness_eigenfunctional_commutative_monoid`, `witness_eigenfunctional_commutative_semigroup`, `witness_eigenfunctional_commutative_monoid_of_bddAbove`, `witness_eigenfunctional_commutative_semigroup_of_bddAbove`, `witness_isNonsingular_of_locallyConvexSpace` |
| Umbrella export | `Papers/arxiv_2512_10646.lean` | Re-exports all modules above |

## Formalization Notes

None.
