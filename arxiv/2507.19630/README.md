# Graded Quantitative Narrowing (`arXiv:2507.19630`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Graded Quantitative Narrowing* by Mauricio Ayala-Rincón, Thaynara Arielly de Lima, Georg Ehling, and Temur Kutsia (`arXiv:2507.19630`). Every definition, lemma, remark, theorem, corollary, and concrete example/counterexample in the compiled source (`main.tex`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2507_19630`.

## Source & Attribution

- **Title**: *Graded Quantitative Narrowing*
- **Author(s)**: Mauricio Ayala-Rincón, Thaynara Arielly de Lima, Georg Ehling, Temur Kutsia
- **Copyright**: Copyright © 2025 Mauricio Ayala-Rincón, Thaynara Arielly de Lima, Georg Ehling, Temur Kutsia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19630 (`arXiv:2507.19630v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2507_19630.BasicNarrowingCompletenessConjecture` formalizes the paper's open conjecture (`main.tex:1005-1008`) as a `Prop` definition; no theorem in this package assumes it.

## Modules

Re-exported via [Papers/arxiv_2507_19630.lean](Papers/arxiv_2507_19630/), building directly on Mathlib's `FirstOrder.Language.Term` (`Mathlib.ModelTheory.Syntax`) and `TauCeti.ModelTheory.Term.Substitution` (`varFinset` and substitution lemmas):

| Module | Contents |
| :--- | :--- |
| [Quantale.lean](Papers/arxiv_2507_19630/Quantale.lean) | Quantales, Lawverean quantales, quantitative ternary relations (`QRel`), quantale homomorphisms, CBEs, concrete quantales (`BooleanQuantale`, `LawvereQuantale`, `StrongLawvereQuantale`), and counterexample witnesses |
| [Terms.lean](Papers/arxiv_2507_19630/Terms.lean) | Graded signatures, positions, subterms, replacement, ground and linear terms, position and variable grades (`posGrade`, `varGrade`), and the extended signature `ℱ' = ℱ ∪ {=?, true}` |
| [Subst.lean](Papers/arxiv_2507_19630/Subst.lean) | Finite-domain substitutions, composition, idempotence, renamings, subsumption order, syntactic unifiers, and MGUs |
| [Unification.lean](Papers/arxiv_2507_19630/Unification.lean) | Martelli–Montanari syntactic unification, existence of idempotent MGUs, outside-variable injectivity, and fresh-variable `=?`-MGU reduction |
| [LinearUnification.lean](Papers/arxiv_2507_19630/LinearUnification.lean) | Linear-vs-arbitrary MGU existence and linearity preservation across right-linear narrowing steps |
| [Rewriting.lean](Papers/arxiv_2507_19630/Rewriting.lean) | Graded equational theories (Fig. 1), balanced presentations, context lemmas (`lem:graded_contexts`, `cor:GradedReplacementInContext`), graded TRSs, quantitative Church–Rosser (`lem:CR`), and completeness of convertibility and joinability (`lem:rewriting:completeness`) |
| [Narrowing.lean](Papers/arxiv_2507_19630/Narrowing.lean) | Ordinary and basic graded narrowing, right-ground basicness (`rem:rightground:basic`), the `BQNarrow` calculus (Table 2), Remark 4 idempotence preservation (`remark:idemp_substitutions`), simulation (`lem:narrowing:relation:to:calculus`), unification-set preservation (`lem:unifSetEquations`), and soundness (`cor:soundness`) |
| [Completeness.lean](Papers/arxiv_2507_19630/Completeness.lean) | Weak completeness of ordinary quantitative narrowing (`lem:weak:completeness`), `BasicNarrowingCompletenessConjecture`, lifting basic narrowing over `R'` to `BQNarrow` (`cor:basic:narrowing:to:calculus`), and weak completeness of `BQNarrow` (`cor:weak:completeness:qnarrow:rewriting`, `cor:weak:completeness:qnarrow:theory`) |
| [Examples.lean](Papers/arxiv_2507_19630/Examples.lean) | 1-step diamond confluence criterion, Peano quantitative narrowing example (`main.tex:643-681`), and the full cubic completeness counterexample (`ex:counterexample:cubic`, `main.tex:912-943`) |
| [Counterexamples.lean](Papers/arxiv_2507_19630/Counterexamples.lean) | Non-right-linear linear-problem counterexample (`main.tex:945-948`), non-balanced basic-narrowing counterexample (`main.tex:996-1002`), innermost sub-optimality (`main.tex:1011-1014`), `lem:unifSetEquations` fixpoint counterexample, and unconditional joint-hypothesis non-vacuity witnesses (`headline_theorems_nonvacuous`) |

## Statement Mapping

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2507_19630.*`) |
| :--- | :--- |
| Def. Quantale (`main.tex:233-235`) | `IsQuantale` |
| Def. Lawverean quantales (`main.tex:243-246`) | `IsIntegralQuantale`, `IsCointegralQuantale`, `IsLawvereanQuantale` |
| Ex. / Table 1 Concrete quantales (`main.tex:249-268`) | `BooleanQuantale`, `LawvereQuantale`, `StrongLawvereQuantale` |
| Rem. Monotonicity & integrality (`main.tex:270-280`) | `quantale_mul_le_mul_left`, `quantale_mul_le_mul_right`, `mul_le_inf_of_integral` |
| Def. `def:qtnr` Quantitative ternary relations (`main.tex:286-301`) | `QRel`, `QRel.comp`, `QRel.diag`, `QRel.pow`, `QRel.transGen`, `QRel.reflTransGen` |
| Def. `def:hom` Quantale homomorphism & CBEs (`main.tex:308-333`) | `QuantaleHom`, `CBE`, `CBE.id`, `CBE.constOne`, `LawvereQuantale.scaleCBE` |
| Def. Graded signature, terms, positions, substitutions (`main.tex:338-367`) | `GradedSignature`, `Position`, `posFinset`, `subtermAt`, `replaceAt`, `vposFinset`, `nvposFinset`, `IsGround`, `IsLinear`, `Subst`, `Subst.le`, `TermLe` |
| Def. Position & variable grades (`main.tex:369-385`) | `posGrade`, `varGrade` |
| Def. & Fig. 1 Graded equational theory (`main.tex:387-417`) | `GradedEq`, `GradedEq.join_finset` |
| Def. Balanced equational theory (`main.tex:419-420`) | `IsBalancedRel`, `IsBalancedRel.gradedEq` |
| Lem. `lem:graded_contexts` Graded Context Rule (`main.tex:423-439`) | `GradedEq.context` |
| Cor. `cor:GradedReplacementInContext` (`main.tex:441-446`) | `GradedEq.context_one` |
| `(E, ε)`-unification problem (`main.tex:448-456`) | `IsEUnifier` |
| Def. `def:graded:trs:no:weakening` Graded TRS (`main.tex:458-467`) | `GradedTRS`, `RewriteStep`, `RewriteStar` |
| Def. `def:lin_grs` Linear & ground TRSs (`main.tex:477-482`) | `IsLeftLinear`, `IsRightLinear`, `IsLinearTRS`, `IsLeftGround`, `IsRightGround` |
| Def. `def:convertibility:joinability` (`main.tex:488-493`) | `RewriteRev`, `ConvertStep`, `Convertible`, `Joinable` |
| Extended signature `ℱ'`, `R'`, & Remark (`main.tex:494-498`) | `extLang`, `extSig`, `extRules`, `extTRS`, `joinable_iff_extRewriteStar_true` |
| Def. Confluence (`main.tex:501-503`) | `IsConfluent` |
| Lem. `lem:CR` Quantitative Church–Rosser (`main.tex:506-523`) | `quantitative_church_rosser`, `joinable_imp_convertible` |
| Lem. Convertibility implies graded equality (`main.tex:527-540`) | `convertible_imp_gradedEq` |
| Lem. `lem:rewriting:completeness` (`main.tex:542-610`) | `gradedEq_imp_finset_convertible` |
| Cor. Confluent joinability completeness (`main.tex:612-615`) | `gradedEq_imp_finset_joinable` |
| Def. `def:narrowing_alt` Graded narrowing (`main.tex:621-641`) | `NarrowStepData`, `NarrowStep`, `NarrowDerivation`, `NarrowStar` |
| Ex. Peano approximate unification (`main.tex:643-681`) | `peanoSig`, `peanoTRS`, `peano_solution_zero`, `peano_solution_one` |
| Def. Basic graded narrowing (`main.tex:685-696`) | `basicStep`, `IsBasicFrom`, `IsBasic`, `finalBasicPos` |
| Rem. `rem:rightground:basic` (`main.tex:699-718`) | `isBasic_of_isLinear_of_isRightGround` |
| Table 2 `BQNarrow` calculus (`main.tex:724-757`) | `BQConfig`, `BQNarrowStep`, `BQNarrowStar`, `BQNarrowPlus` |
| Rem. `remark:idemp_substitutions` (`main.tex:759-765`) | `BQIdempInv`, `bqNarrowStep_preserves_idempInv` |
| Lem. `lem:narrowing:relation:to:calculus` (`main.tex:774-805`) | `basicNarrowing_to_bqNarrow` |
| Lem. `lem:unifSetEquations` (`main.tex:813-838`) | `bqNarrow_unifSetEquations_factor`, `bqNarrow_unifSetEquations` |
| Thm. Soundness of `BQNarrow` (`main.tex:840-892`) | `bqNarrow_sound_ext`, `bqNarrow_sound` |
| Cor. `cor:soundness` (`main.tex:894-896`) | `bqNarrow_sound_unifier` |
| Ex. `ex:counterexample:cubic` (`main.tex:912-943`) | `cubicSig`, `cubicTRS`, `cubic_solution_c_deg3`, `cubic_bqNarrow_d_deg4`, `cubic_bqNarrow_no_deg3` |
| Ex. Non-right-linear linear problem (`main.tex:945-948`) | `nonRLSig`, `nonRLTRS`, `nonRL_problem_isLinear`, `nonRL_solution_c_deg3` |
| Thm. `lem:weak:completeness` (`main.tex:951-993`) | `narrowing_weak_completeness`, `narrowing_weak_completeness_star` |
| Ex. Non-balanced basic narrowing (`main.tex:996-1002`) | `nonBalSig`, `nonBalTRS`, `nonBalTRS_not_isBalancedRel`, `nonBal_gradedEq_deg1`, `nonBal_basic_narrowing_deg3`, `nonBal_basic_narrowing_ge3` |
| Conj. Basic narrowing completeness (`main.tex:1005-1008`) | `BasicNarrowingCompletenessConjecture` |
| Ex. Innermost rewriting sub-optimality (`main.tex:1011-1014`) | `innerSig`, `innerTRS`, `inner_outermost_deg0`, `inner_innermost_deg2`, `inner_deg2_lt_deg0` |
| Thm. `cor:basic:narrowing:to:calculus` (`main.tex:1018-1036`) | `basicNarrowing_ext_to_bqNarrow` |
| Cor. `cor:weak:completeness:qnarrow:rewriting` (`main.tex:1039-1048`) | `bqNarrow_weak_completeness_convertible` |
| Cor. `cor:weak:completeness:qnarrow:theory` (`main.tex:1050-1058`) | `bqNarrow_weak_completeness_gradedEq` |

## Design Notes

- **Nonempty finite joins in `(Join)` (`main.tex:412`)**: In Figure 1 (`main.tex:412`), `(Join)` combines nonempty finite families $\varepsilon_1 \vee \dots \vee \varepsilon_n$ ($n \ge 1$), matching `lem:rewriting:completeness` (`main.tex:544`) and `cor:weak:completeness:qnarrow:theory` (`main.tex:1056`). `GradedEq.join` (binary) together with derived `GradedEq.join_finset` captures nonempty finite joins cleanly without deriving $\bot \Vdash t =_E s$ for arbitrary terms.
- **Fresh rule variants and MGU restriction (`main.tex:788, 1005-1008, 1018-1036`)**:
  - Standardizing apart across multi-step narrowing derivations (used implicitly as $l = l\sigma_1$ at `main.tex:788` and freshness of the variable in $x =^? x \mapsto \mathrm{true}$ at `main.tex:1027`) is recorded explicitly via `IsStandardizedApart`, which `narrowing_weak_completeness` produces automatically.
  - In the proof of `cor:basic:narrowing:to:calculus` (`main.tex:1030`), restricting an arbitrary MGU $\rho$ of $u =^? v$ and $x_0 =^? x_0$ to $\mathcal{V}(u, v)$ may still map variables of $u, v$ to the fresh variable $x_0$. Using `exists_mgu_of_eqTerm_fresh_var`, we construct an MGU $\rho'$ of $(u, v)$ agreeing with $\rho$ outside $\{x_0\}$, proving the exact theorem statement $\sigma|_{\mathcal{V}(t, s)} = \sigma'|_{\mathcal{V}(t, s)}$ in `basicNarrowing_ext_to_bqNarrow`.
  - In the open conjecture (`main.tex:1005-1008`), `R'` in the conclusion is a minor notation slip for `R`; `BasicNarrowingCompletenessConjecture` uses `R` consistently.

## Formalization Notes

During formalization of `arXiv:2507.19630` (`main.tex`), two technical points in the compiled source required precision refinements, each accompanied by compiling counterexample theorems under standard Lean axioms; every theorem of the paper holds and is proved in full:

1. **Empty joins of $\kappa^\star$ and pointwise tensor of CBEs (`main.tex:308-333`, `arXiv:2507.19630`)**:
   - Definition `def:hom` (`main.tex:308-314`) defines quantale homomorphisms as preserving arbitrary joins (including the empty join $\bigvee \emptyset = \bot$), whereas Notation (`main.tex:329`) treats the constant function $\kappa^\star(\alpha) = \kappa$ as a CBE. On any nontrivial quantale ($\kappa \neq \bot$), $\kappa^\star(\bot) = \kappa \neq \bot$, so $\kappa^\star$ preserves all nonempty joins rather than the empty join; witnessed by `Papers.arxiv_2507_19630.constOne_not_full_sSup`.
   - Remark (`main.tex:321-327`) extends $\otimes$ pointwise to CBEs via $(\phi \otimes \psi)(\alpha) = \phi(\alpha) \otimes \psi(\alpha)$. On non-totally ordered Lawverean quantales, the pointwise tensor of two quantale homomorphisms need not preserve binary joins; witnessed on the four-element diamond Lawverean quantale (`DiamondQuantale`) by `Papers.arxiv_2507_19630.DiamondQuantale.swapHom_mul_id_not_map_sup`.
   - Accordingly, `CBE Ω` requires preservation of `1`, `*`, and nonempty suprema (`map_sSup'`), which encompasses `CBE.id`, `CBE.constOne`, and `LawvereQuantale.scaleCBE c` for all $c \ge 0$ (`main.tex:318-320`) and suffices for all position-grade and rewriting-completeness arguments (`lem:rewriting:completeness`), while `varGrade` is valued in monoid homomorphisms `Ω →* Ω`, preserving the exact algebra of `IsBalancedRel.gradedEq`.

2. **Remark 4 fixpoint invariant in Lemma `lem:unifSetEquations` (`main.tex:813-838`, `arXiv:2507.19630`)**:
   - The `(SU)` case of the proof of `lem:unifSetEquations` (`main.tex:831`) appeals to Remark `remark:idemp_substitutions` (`main.tex:759-765`) to conclude that $\sigma_1 = \sigma\rho$ unifies $C$. For an arbitrary intermediate configuration $(e; C; \sigma; \delta)$ whose $\sigma$ does not fix the variables of $C$, a single `(SU)` step can fail to unify $C$: for $C = [(x, a)]$ and $\sigma = \{x \mapsto b\}$ with $a \neq b$, `(SU)` with $\rho = \{x \mapsto a\}$ produces $\sigma\rho = \{x \mapsto b\}$, which does not unify $C$; witnessed by `Papers.arxiv_2507_19630.unifSetEquations_counterexample_without_fixpoint`.
   - We prove the unconditional factorization lemma `bqNarrow_unifSetEquations_factor` ($\exists \theta,\; \sigma' = \sigma \theta \land \mathrm{Unifies}\,C\,\theta$), the literal `bqNarrow_unifSetEquations` under the Remark 4 fixpoint invariant $\forall (u, v) \in C,\; u\sigma = u \land v\sigma = v$ (preserved from initial configurations by `bqNarrowStep_preserves_idempInv`), and the soundness theorem `bqNarrow_sound` and corollary `cor:soundness` (`bqNarrow_sound_unifier`) unconditionally.
