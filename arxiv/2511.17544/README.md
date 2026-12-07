# The Strict 2-Category Structure of Distorted Monoidal Categories

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joaquim Reizi Higuchi, *The Strict 2-Category Structure of Distorted Monoidal Categories* (`arXiv:2511.17544`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

Every compiled definition, lemma, proposition, theorem, example, and corollary in `T1.tex` is formalized in `namespace Papers.arxiv_2511_17544` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero `sorry`s and zero custom axioms. Two compiled claims in `T1.tex` that require clarification or sharpening relative to their literal statements are documented under `## Formalization Notes` below together with compiling counterexamples and proved repairs.

## Canonical Upstream Foundations

- `Mathlib.CategoryTheory.Monoidal.{Category,Braided.Basic,Functor,NaturalTransformation}` (`MonoidalCategory`, `BraidedCategory`, `SymmetricCategory`, `Functor.LaxMonoidal`, `NatTrans.IsMonoidal`)
- `Mathlib.CategoryTheory.Bicategory.{Basic,Strict.Basic,Adjunction.Basic}` (`Bicategory`, `Bicategory.Strict`, `Bicategory.Equivalence`)
- `Mathlib.CategoryTheory.GradedObject.{Monoidal,Braiding}` and `Mathlib.Algebra.Category.ModuleCat.Monoidal.{Basic,Symmetric,Closed}`
- `TauCeti.CategoryTheory.GradedObject` and `PaperLib.Algebra.CategoricalSupergeometry.KoszulBraiding`
- `PaperLib.CategoryTheory.HigherDimensional.Biequivalence` (`TauCeti.Biequivalence`, `Pseudofunctor.biequivalenceOfBiessSurjOfLocalEquivalence`)
- `PaperLib.CategoryTheory.HigherDimensional.TwoMonad.{Basic,PseudoAlgebra}` (strict `2`-functors, strict `2`-natural transformations, strict `2`-monads, pseudo-algebras, lax morphisms, algebra `2`-cells, and `Bicategory.Strict T.PseudoAlgebra`)

## Module Map

| Module | Paper Source (`T1.tex`) | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2511_17544.lean` | All sections | Umbrella re-export of all paper modules |
| `Papers/arxiv_2511_17544/Defs.lean` | Section 1, Section 2 (`def:distmoncat`, `rem:D4-redundancy`, `def:s-lax-functor`, `def:mon-nat`) | `DistortedMonoidalCategory`, `DistMon`, `IsLaxDistorted`, `LaxDistortedFunctor`, `LaxDistortedFunctor.Hom`, `distortion_unitDistortion_comm`, `oriented_yang_baxter` |
| `Papers/arxiv_2511_17544/Auxiliary.lean` | Section 3 (`lem:comp-def` through `lem:id-monoidal`) | All 13 auxiliary composition, naturality, and identity lemmas |
| `Papers/arxiv_2511_17544/StrictTwoCategory.lean` | Section 4 (`thm:T1-2cat`, `eq:strict-lax-assoc`, `eq:strict-unit-assoc`) | `Bicategory DistMon`, `Bicategory.Strict DistMon`, all 6 clauses of Theorem 4.1, and counterexamples to the unqualified horizontal unit identity at `T1.tex:676` |
| `Papers/arxiv_2511_17544/IdempotentTwist.lean` | Section 5 (`ex:braided`, `prop:twist-by-e`) | Braided embedding `distortedOfBraided`, printed Proposition 5.2 (`twistByIdempotent`), collapse lemmas for `(E2^α_L)`/`(E2^α_R)`, and non-collapsing braided twisting cocycle repair (`twistByBraidedCocycle`, `degZeroGuardProjector`) |
| `Papers/arxiv_2511_17544/SuperParityObstruction.lean` | Section 5 (`ex:super-e`) | Super-parity projector on `SuperGradedObject (ModuleCat k)`, balanced associativity `(E2_bal)`, failure of `(B^α_L)`, `(B^α_R)`, `(D3)`, and refutations of `(E2^α_L)` and `(E2^α_R)` |
| `Papers/arxiv_2511_17544/GradedDistortion.lean` | Section 2 (`rem:scope-SLambda`), Section 5 (`ex:N-graded-Lambda`, `ex:D4-counter`), Section 6.2 (`prop:Lambda-vect`, `prop:Lambda-graded`) | Graded character existence principle, `ℕ`-graded power distortions, `(D4)` independence counterexample, `(SΛ)` totalization obstructions, and `Vect_k` rigidity |
| `Papers/arxiv_2511_17544/FreeDistorted.lean` | Section 6.1 (`sec:2monad-presentation`) | Free distorted monoidal category `FreeDistorted C`, universal lift, and endofunctor/unit/multiplication data for `T_σ` |
| `Papers/arxiv_2511_17544/TwoMonadFunctor.lean` | Section 6.1 (`sec:2monad-presentation`, `prop:Tsigmaalgebras`) | Strict `2`-monad `tsigmaTwoMonad` on `Cat` and forward strict pseudofunctor `distMonToPseudoAlgebra` |
| `Papers/arxiv_2511_17544/TwoMonadLocalEquiv.lean` | Section 6.1 (`prop:Tsigmaalgebras`) | Hom-category equivalence `pseudoAlgebraHomCatEquiv` and `IsLocalEquivalence` for `distMonToPseudoAlgebra` |
| `Papers/arxiv_2511_17544/TwoMonadSlices.lean` | Section 6.1 (`prop:Tsigmaalgebras`) | Componentwise unit-triangle and associativity-pentagon coherence slices for `tsigmaTwoMonad.PseudoAlgebra` |
| `Papers/arxiv_2511_17544/TwoMonadUnpack.lean` | Section 6.1 (`prop:Tsigmaalgebras`) | Unpacking any `T_σ`-pseudo-algebra into `pseudoAlgebraToDistMonObj : DistMon` |
| `Papers/arxiv_2511_17544/TwoMonadPresentation.lean` | Section 6.1 (`prop:Tsigmaalgebras`, `cor:strict2cat-from-Tsigma`) | Roundtrip equivalence `pseudoAlgebraRoundtripEquiv`, biessential surjectivity, biequivalence `distMonPseudoAlgebraBiequiv`, and concrete recovery of Theorem 4.1 (`cor:strict2cat-from-Tsigma`) |

## Formalization Notes

The following two compiled claims in `T1.tex` (`arXiv:2511.17544`) do not hold literally as printed under the paper's standing assumptions; each is formalized with a compiling standard-Lean-axioms counterexample and a proved sharp repair.

1. **Horizontal unit equation in Theorem 4.1(4) (`T1.tex:676`):**
   The displayed equation $\mathrm{Id}_G \ast \theta = \theta = \theta \ast \mathrm{Id}_F$ does not restrict $G$ and $F$ to the identity $1$-morphisms $\mathrm{Id}_{\mathcal{D}}$ and $\mathrm{Id}_{\mathcal{C}}$, whereas the proof (`T1.tex:729, 733`) computes the whiskered components $(\mathrm{Id}_G \ast \theta)_X = G(\theta_X)$ and $(\phi \ast \mathrm{Id}_F)_X = \phi_{FX}$. For general $G$ and $F$, the horizontal composites $\mathrm{Id}_G \ast \theta$ and $\phi \ast \mathrm{Id}_F$ need not coincide with $\theta$ and $\phi$ even when $G \circ F_i = F_i$ (resp. $G_i \circ F = G_i$) holds strictly. Counterexamples on the non-degenerate distorted monoidal category `NatAddIntCat` are proved as `Papers.arxiv_2511_17544.exists_hcomp_id_left_ne` and `Papers.arxiv_2511_17544.exists_hcomp_id_right_ne` (`Papers/arxiv_2511_17544/StrictTwoCategory.lean`). Restricting to $F = \mathrm{Id}_{\mathcal{C}}$ and $G = \mathrm{Id}_{\mathcal{D}}$ yields the horizontal unit laws `Papers.arxiv_2511_17544.strictTwoCat_clause4_unit_left` and `Papers.arxiv_2511_17544.strictTwoCat_clause4_unit_right`, alongside the whiskering component formulas `strictTwoCat_clause4_whisker_left_app` and `strictTwoCat_clause4_whisker_right_app`.

2. **Unbalanced multiplicativity axioms `(E2^α_L)` and `(E2^α_R)` in Proposition 5.2 and Example 5.3 (`T1.tex:822-835, 989, 1014, 1159`):**
   - In Example 5.3 (`T1.tex:976-990, 1014`), the text states that the super-parity projector $e_{V,W}$ on $\mathbf{SVect}_k$ satisfies the unbalanced typed multiplicativity axioms $(\textnormal{E2}^\alpha_{\mathrm{L}})$ and $(\textnormal{E2}^\alpha_{\mathrm{R}})$ of Proposition 5.2, while lines 979–988 verify the *balanced* associativity identity $\alpha_{V,W,Z} \circ e_{V\otimes W, Z} \circ (e_{V,W} \otimes \mathrm{Id}_Z) = (\mathrm{Id}_V \otimes e_{W,Z}) \circ e_{V, W\otimes Z} \circ \alpha_{V,W,Z}$. Both unbalanced laws fail on $e_{V,W}$ (on homogeneous elements of parities $(1,1,0)$ and $(0,1,1)$), proved as `Papers.arxiv_2511_17544.not_leftUnbalancedMult_superParityProjector`, `Papers.arxiv_2511_17544.not_rightUnbalancedMult_superParityProjector`, and `Papers.arxiv_2511_17544.not_isEquivariantIdempotentCocycle_superParityProjector` (`Papers/arxiv_2511_17544/SuperParityObstruction.lean`), alongside the proved balanced law `superParityProjector_balanced_assoc` and the sliding/hexagon obstructions `not_leftSliding_superParityProjector`, `not_rightSliding_superParityProjector`, `not_hexagonLeft_superParityDistortion`, `not_hexagonRight_superParityDistortion`.
   - More generally, in any braided monoidal category, either unbalanced law $(\textnormal{E2}^\alpha_{\mathrm{L}})$ or $(\textnormal{E2}^\alpha_{\mathrm{R}})$ together with binaturality $(\textnormal{E0})$ and unit normalization $(\textnormal{E1})$ forces $e_{X,Y} = \mathrm{Id}_{X\otimes Y}$ for all $X, Y$ (take $Z = \mathbf{I}$ or $X = \mathbf{I}$), proved as `Papers.arxiv_2511_17544.idempotent_eq_id_of_left_axioms` and `Papers.arxiv_2511_17544.idempotent_eq_id_of_right_axioms` (`Papers/arxiv_2511_17544/IdempotentTwist.lean`). Hence Proposition 5.2 holds literally (`twistByIdempotent`), but every instance collapses to $\sigma = \beta$ rather than producing non-invertible twists (`T1.tex:1159`). Replacing $(\textnormal{E2}^\alpha_{\mathrm{L}}) + (\textnormal{B}^\alpha_{\mathrm{L}})$ and $(\textnormal{E2}^\alpha_{\mathrm{R}}) + (\textnormal{B}^\alpha_{\mathrm{R}})$ by the braided-cocycle hexagon laws $(\textnormal{E}_{\mathrm{hex,L}})$ and $(\textnormal{E}_{\mathrm{hex,R}})$ yields `Papers.arxiv_2511_17544.IsBraidedTwistingCocycle` and `Papers.arxiv_2511_17544.twistByBraidedCocycle`, realized by the genuinely non-invertible distortion `Papers.arxiv_2511_17544.degZeroGuardProjector` (`Papers.arxiv_2511_17544.not_isIso_degZeroGuard_distortion`) on `GradedObject ℕ (ModuleCat k)`.

## Source & Attribution

- **Title**: *The Strict 2-Category Structure of Distorted Monoidal Categories*
- **Author(s)**: Joaquim Reizi Higuchi
- **Copyright**: Copyright © 2025 Joaquim Reizi Higuchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.17544 (`arXiv:2511.17544v1`); arXiv math.CT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
