# Admissibility of Substitution Rule in Cyclic-Proof Systems (`arXiv:2510.14749`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kenji Saotome and Koji Nakazawa, *Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`).

All definitions, lemmas, theorems, worked examples, remarks, and counterexamples in `main.tex` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2510_14749`.

## Source & Attribution

- **Title**: *Admissibility of Substitution Rule in Cyclic-Proof Systems*
- **Author(s)**: Kenji Saotome, Koji Nakazawa
- **Copyright**: Copyright © 2025 Kenji Saotome, Koji Nakazawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14749 (`arXiv:2510.14749v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2510_14749/Subst.lean` | Finite-support substitutions on `FirstOrder.Language.Term`, atomic substitutions, `PSClosure`, Lemma 3, Remark after Lemma 3 |
| `Papers/arxiv_2510_14749/AbstractCyclic.lean` | Abstract `CyclicSystem`, `SatisfiesSubstApp`, infinitary & cyclic pre-proofs/proofs |
| `Papers/arxiv_2510_14749/TreeUnfolding.lean` | Lemma 2 (`unfold_cyclic_to_inf`) |
| `Papers/arxiv_2510_14749/LiftBase.lean` | `InfSubstChain`, `LiftedState`, base state `liftedStateZero` |
| `Papers/arxiv_2510_14749/LiftStep.lean` | Single depth-step substitution lifting (`stepPreProof`, `stepInfProof`) |
| `Papers/arxiv_2510_14749/LiftSubst.lean` | Lemma 5 (`lift_subst_to_depth`, `lift_subst_to_depth_nonempty_theta`) |
| `Papers/arxiv_2510_14749/Truncate.lean` | Lemma 6 (`truncate_to_subst_free_preproof`), `correspondingPath`, Lemma 7 (`trace_from_plus_to_minus`), `atomic_subst_admissible_rules` |
| `Papers/arxiv_2510_14749/FOLID.lean` | `FOL_ID` locally nameless syntax, sequents, inductive definition sets, standard-model least-fixed-point semantics |
| `Papers/arxiv_2510_14749/CLKID.lean` | `LKID^ω` / `CLKID^ω` rules, trace steps, Theorem 1 (`lkid_omega_sound`, `clkid_sound`) |
| `Papers/arxiv_2510_14749/CLKIDSubstApp.lean` | Lemma 4 (`clkid_satisfiesSubstApp`), Remark after Lemma 4 (`composite_not_substApp`) |
| `Papers/arxiv_2510_14749/BridgeGadget.lean` | Generic substitution-replacement bridge gadgets (`BridgeGadget`) |
| `Papers/arxiv_2510_14749/GadgetSplice.lean` | Splicing composite-substitution gadgets into cyclic proofs (`elim_composite_subst_of_gadgets`) |
| `Papers/arxiv_2510_14749/CompositeElim.lean` | Lemma 1 (`elim_composite_subst`), Theorem 2 (`subst_admissible_clkid`), Theorem 3 (`atomic_subst_admissible_clkid_rules`), Theorem 4 (`atomic_subst_admissible_clkid_cutFree`) |
| `Papers/arxiv_2510_14749/OtherSystems.lean` | Section 4 `CLKID_- + (fresh L)` (`subst_admissible_clkid_freshL`), `(UL')` counterexample (`ulPrime_provable_with_subst`, `ulPrime_not_provable_without_subst`), Section 5 contrast (`ulPrime_clkid_cutFree_substFree`) |
| `Papers/arxiv_2510_14749/CSL.lean` | Symbolic-heap Separation Logic `CSL^ω`, `csl_satisfiesSubstApp`, Theorem 5 (`subst_admissible_csl`, `subst_admissible_csl_cutFree`) |
| `Papers/arxiv_2510_14749/Examples.lean` | Examples 1–3 (`neoPhi`, `neo_exists_cyclicProof`, `neo_exists_infProof`), non-vacuity witnesses (`neoTarget_valid`, `neo_provable_without_subst_cutFree`, `neo_provable_clkidFresh_without_subst`, `ls_exists_cyclicProof`, `ls_provable_without_subst_cutFree`), formalization-note counterexamples (`printed_notR_unsound`, `printed_impR_unsound`) |
| `Papers/arxiv_2510_14749.lean` | Top-level umbrella re-exporting all 16 submodules |

## Correspondence with Source Paper (`main.tex`)

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2510_14749.*`) |
| :--- | :--- |
| Definition 1: Formulas (`L266-282`) | `FOLIDSignature`, `BoundedFormula`, `Formula` (`FOLID.lean`) |
| Definition 2: Definition sets (`L297-303`) | `Production`, `IndDefSet` (`FOLID.lean`) |
| Example 1: `N`, `E`, `O` (`L305-314`) | `neoSig`, `prodN0`, `prodNs`, `prodE0`, `prodEs`, `prodOs`, `neoPhi` (`Examples.lean`) |
| Definition 3: Sequents (`L317-321`) | `Sequent`, `StdModel`, `IndPredInterp`, `Realize`, `Sequent.Valid` (`FOLID.lean`) |
| Definition 4: Inference rules (`L328-398`) | `CLKIDRule`, `ValidCLKIDRule`, `clkidSystem` (`CLKID.lean`) |
| Definition 5: Paths (`L407-411`) | `InfPreProof`, `InfPreProof.InfPath` (`AbstractCyclic.lean`) |
| Definition 6: Traces (`L413-419`) | `CLKIDTraceStep` (`CLKID.lean`), `InfPreProof.HasInfProgressingTrace` (`AbstractCyclic.lean`) |
| Definition 7: Proofs of `LKID^ω` (`L422-425`) | `InfPreProof.GlobalTraceCondition`, `InfProof` (`AbstractCyclic.lean`) |
| Example 2: `ex: proof NEO inf` (`L427-433`) | `neo_exists_infProof` (`Examples.lean`) |
| Theorem 1: Soundness of `LKID^ω` (`L443-445`) | `lkid_omega_sound`, `clkid_sound` (`CLKID.lean`) |
| Definition 8: Pre-proofs of `CLKID^ω` (`L452-455`) | `CyclicPreProof` (`AbstractCyclic.lean`) |
| Definition 9: Paths of `CLKID^ω` (`L458-461`) | `CyclicPreProof.CyclicPath`, `CyclicProof` (`AbstractCyclic.lean`) |
| Example 3: `ex: proof NEO cycle` (`L465-470`) | `neo_exists_cyclicProof` (`Examples.lean`) |
| Lemma 1: `lemm: prplus to prvar` (`L505-537`) | `elim_composite_subst` (`CompositeElim.lean`) |
| Remark 1 after Lemma 1 (`L539-545`) | Reflected in `clkidSingleVarGadget` using `(Cut)`, `(=R)`, `(=L)` (`CompositeElim.lean`) and cut-free `freshLSingleVarGadget` (`OtherSystems.lean`) |
| Lemma 2: `lemm: prplus to promega` (`L555-571`) | `unfold_cyclic_to_inf` (`TreeUnfolding.lean`) |
| Definition 10: Partial-substitution closure (`L597-605`) | `TermIsAtomic`, `Subst`, `PSClosure` (`Subst.lean`) |
| Lemma 3: `lemm: psc atomic and finite` (`L611-616`) | `psClosure_isAtomic`, `psClosure_finite` (`Subst.lean`) |
| Remark 2 after Lemma 3 (`L618-621`) | `psClosure_infinite_of_composite` (`Subst.lean`) |
| Definition 11: Substitution-application property (`L623-637`) | `CyclicSystem.SatisfiesSubstApp` (`AbstractCyclic.lean`) |
| Lemma 4: `lemm: subst-app property` (`L641-682`) | `clkid_satisfiesSubstApp` (`CLKIDSubstApp.lean`) |
| Remark 3 after Lemma 4 (`L685-695`) | `composite_not_substApp` (`CLKIDSubstApp.lean`) |
| Lemma 5: `lemm: promega to prd` (`L698-782`) | `lift_subst_to_depth`, `lift_subst_to_depth_nonempty_theta` (`LiftSubst.lean`) |
| Lemma 6: `lemm: prd to prminus` (`L817-852`) | `truncate_to_subst_free_preproof` (`Truncate.lean`) |
| Definition 12: Corresponding path (`L859-879`) | `correspondingPath` (`Truncate.lean`) |
| Lemma 7: `lemm: trace from plus to minus` (`L895-900`) | `trace_from_plus_to_minus` (`Truncate.lean`) |
| Theorem 2: `thm: adm subst in CSL` (`L903-906`) | `subst_admissible_clkid` (`CompositeElim.lean`) |
| Theorem 3: Rule-preserving atomic `(Subst)` (`L909-911`) | `atomic_subst_admissible_clkid_rules` (`CompositeElim.lean`), `atomic_subst_admissible_rules` (`Truncate.lean`) |
| Section 4: `(UL')` non-admissibility counterexample (`L925-942`) | `ulPrimeSystem`, `ulPrime_provable_with_subst`, `ulPrime_not_provable_without_subst` (`OtherSystems.lean`) |
| Section 4: Admissibility in `CLKID_- + (fresh L)` (`L944-949`) | `clkidFreshSystem`, `clkidFresh_satisfiesSubstApp`, `subst_admissible_clkid_freshL` (`OtherSystems.lean`) |
| Theorem 4: `thm: adm subst in LK` (`L956-959`) | `atomic_subst_admissible_clkid_cutFree` (`CompositeElim.lean`) |
| Theorem 5: `thm: adm subst in CSLM` (`L963-966`) | `cslSystem`, `csl_satisfiesSubstApp`, `subst_admissible_csl`, `subst_admissible_csl_cutFree` (`CSL.lean`) |
| Section 5: Conclusion contrast for `P(x) ⊢` (`L974-985`) | `ulPrime_clkid_cutFree_substFree` (`OtherSystems.lean`) |

## Formalization Notes

Three minor typographical/edge-case discrepancies in `main.tex` (`arXiv:2510.14749`) were identified during formalization, each documented with a compiling witness under standard Lean axioms:

1. **Printed `(¬R)` rule (`main.tex:338`)**: The source prints `(¬R)` with `\Gamma, \Delta \vdash \phi` above the line and `\Gamma \vdash \Delta, \neg\phi` below (swapping `\Delta` and `\phi`). Literally interpreted, this rule is unsound: taking `\Gamma = \Delta = \emptyset` and `\phi = (x = x)`, the premise `\vdash x = x` is valid while `\vdash \neg(x = x)` is invalid (proved in `Papers.arxiv_2510_14749.printed_notR_unsound`). The formalization uses the standard sequent-calculus rule `\Gamma, \phi \vdash \Delta / \Gamma \vdash \Delta, \neg\phi` in `ValidCLKIDRule`.
2. **Printed `(→R)` rule (`main.tex:355-356`)**: The source prints `(→R)` with conclusion `\Gamma \vdash \Delta, \phi \vee \psi` (`\vee` in place of `\to`). Literally interpreted, this rule is unsound: taking `\Gamma = \Delta = \emptyset` and `\phi = \psi = \neg(x = x)`, the premise `\neg(x = x) \vdash \neg(x = x)` is valid while `\vdash \neg(x = x) \vee \neg(x = x)` is invalid (proved in `Papers.arxiv_2510_14749.printed_impR_unsound`). The formalization uses `\Gamma \vdash \Delta, \phi \to \psi` in `ValidCLKIDRule`.
3. **Empty-substitution edge case in Lemma 5 bullet 3 (`main.tex:597-605, 706`)**: By Definition 10 (`main.tex:599-605`), `PSClosure \emptyset X` is generated solely from `\Theta = \emptyset` and is therefore empty (proved in `Papers.arxiv_2510_14749.psClosure_empty_eq_empty`). Consequently, when a cyclic proof `Pr_+^{\mathrm{var}}` contains no `(Subst)` rules (`\Theta(Pr_+^{\mathrm{var}}) = \emptyset`), the identity substitution `\sigma_d(v) = \mathrm{id}` does not lie in `\mathcal{C}_{ps}(\emptyset, \mathrm{FV}(Pr_+^{\mathrm{var}}))`. In `LiftSubst.lean`, we prove both the general form `lift_subst_to_depth` (allowing `(\sigma_d(v) = \mathrm{id} \wedge \Theta(P) = \emptyset) \vee \sigma_d(v) \in \mathcal{C}_{ps}(\Theta(P), \mathrm{FV}(P))`) and the exact source bullet `lift_subst_to_depth_nonempty_theta` under `P.pre.prsubst.Nonempty`; downstream Lemmas 6–7 and Theorems 2–5 hold unconditionally with zero extra hypotheses.
