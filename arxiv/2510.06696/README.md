# Formalization of *Provability Models* (`arXiv:2510.06696`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled source `K-seman.tex` of `arXiv:2510.06696` (submitted 2025-11-19).

### 1. Distinctness hypothesis in Lemma `lm:boxes-are-variables` (§4, `K-seman.tex:1050-1053`)

- **Source statement**: For a $\Box$-free formula $A(p_0, \ldots, p_{m-1})$ and modal formulas $B_0, \ldots, B_{m-1}$, $\vdash_{\mathrm{CL}} A(\Box B_0, \ldots, \Box B_{m-1})$ implies $\vdash_{\mathrm{CL}} A(p_0, \ldots, p_{m-1})$.
- **Note**: As stated, the lemma omits the requirement that the substituted formulas $B_0, \ldots, B_{m-1}$ be pairwise distinct on the variables occurring in $A$. If two distinct variables $p_0 \neq p_1$ are mapped to the same boxed formula, classical tautologies can arise after substitution from non-tautologies.
- **Lean counterexample**: `Papers.arxiv_2510_06696.lm_boxes_are_variables_counterexample` (`Papers/arxiv_2510_06696/Construction.lean`) takes $A = p_0 \to p_1$ and $B_0 = B_1 = \bot$, giving $\vdash_{\mathrm{CL}} \Box\bot \to \Box\bot$ while $\nvdash_{\mathrm{CL}} p_0 \to p_1$.
- **Formalized statement**: `derivesCL_of_subst_box_injOn` and `derivesCL_of_subst_box` (`Papers/arxiv_2510_06696/Construction.lean`) require the map $p \mapsto \Box B_p$ to be injective on `vars φ` (which holds in the subsequent pre-interpolation application).

### 2. Minimality and theorem-closure in Theorems `bases-gl` (§4, `K-seman.tex:1124-1160`) and `bases-ilm` (§5.3, `K-seman.tex:1829-1844`)

- **Source statements**:
  1. Both theorems assert that the recursively constructed model $\bar{\mathcal{P}}$ is the *minimum* provability model with necessitation extending $\mathcal{P}$, i.e., $\mathcal{P}' \supseteq \bar{\mathcal{P}}$ for every provability model $\mathcal{P}' \supseteq \mathcal{P}$ with necessitation (`K-seman.tex:1130-1132`, `1835-1837`).
  2. The construction in `K-seman.tex:1155` inserts $\mathrm{Axioms}(T_w)$ rather than $\{ \varphi \mid T_w \vdash \varphi \}$ into the base set $\Gamma_w$ while setting $\mathrm{Rules}(\bar{T}_w)$ to modus ponens alone.
- **Note**:
  1. Modal completeness is not monotone in the theories of strictly higher worlds: enlarging the theory at a higher world can cause a purely modal implication (such as $\Box p \to \Box\bot$) to fail at a lower world. Consequently, no global minimum provability model with necessitation extending $\mathcal{P}$ need exist.
  2. When a pre-model world theory $T_w$ includes an inference rule outside modus ponens and necessitation, taking only $\mathrm{Axioms}(T_w)$ can lose theorems of $T_w$, violating $\mathcal{P} \subseteq \bar{\mathcal{P}}$.
- **Lean counterexamples**:
  - `bases_gl_minimum_counterexample` and `bases_gl_no_minimum_counterexample` (`Papers/arxiv_2510_06696/Construction.lean`) construct a bi-finite converse well-founded tree pre-model `emptyFin3PreModel` on `(Fin 3, <)` with empty theories and $V(()) = \{2\}$ for which no global minimum unimodal provability model with necessitation exists.
  - `bases_ilm_no_minimum_counterexample` (`Papers/arxiv_2510_06696/InterpretabilityFinitary.lean`) establishes the analogous obstruction for $\mathcal{L}_{\triangleright}$ on `emptyFin3ILMPreModel`.
  - `bases_gl_axioms_vs_proves_counterexample` (`Papers/arxiv_2510_06696/Construction.lean`) gives a 2-world tree pre-model where $T_1$ has axiom $p_0$ and rule $p_0 / p_1$, so $T_1 \vdash p_1$ while the raw-axiom construction fails to prove $p_1$.
- **Amended statements**: `generatedModel` (`Construction.lean`) and `generatedILMModel` (`InterpretabilityBases.lean`) seed $\Gamma_w$ with `{φ | (M.theory w).Proves φ}` and prove `⊆`-minimality (`generatedModel_minimal`, `generatedILMModel_minimal`: any provability model $\mathcal{P}'$ with necessitation satisfying $\mathcal{P} \subseteq \mathcal{P}' \subseteq \bar{\mathcal{P}}$ is l-isomorphic to $\bar{\mathcal{P}}$) together with local minimality along `TrueDep` (`generatedModel_local_minimal`, `generatedILMModel_local_minimal`), which suffices for the proofs of Theorems `completeness-gl-finitary` and `completeness-ilm-finitary`.

### 3. Converse well-foundedness in the Veltman-model definition (§5.1, `K-seman.tex:1471-1505`)

- **Source statement**: Section 5.1 lists six conditions defining a Veltman model $(W, \{\preceq_w\}_{w \in W}, \sqsubset, V)$ without requiring $\sqsubset$ to be converse well-founded (a condition explicitly stated later in §5.3, `K-seman.tex:1907`), and Theorem `ILM-models` states that $\mathbf{ILM}$ is sound and complete for Veltman models.
- **Note**: Without converse well-foundedness of $\sqsubset$, the six listed conditions admit a finite reflexive frame on which Löb's axiom fails.
- **Lean counterexample**: `veltman_cwf_omission_counterexample` (`Papers/arxiv_2510_06696/Interpretability.lean`) exhibits the 1-world reflexive model on `Unit` with $R = \top$ and $S = \top$, which satisfies all six conditions of §5.1 yet refutes $\Box(\Box\bot \to \bot) \to \Box\bot \in \mathbf{ILM}$.
- **Formalized statement**: `ModalLogic.VeltmanFrame` (`PaperLib/Logic/Modal/Interpretability.lean`) includes `wf_inv : WellFounded (fun u w ↦ rel w u)`, under which soundness and finite Veltman completeness hold (`ilm_models_sound_complete` in `Papers/arxiv_2510_06696/Interpretability.lean`).

### 4. Substitution closure in Theorem `GL-sound-Lint` (Appendix A, `K-seman.tex:2377-2380`)

- **Source statement**: $\mathbf{GL} \subseteq \mathrm{PL}(T)$ iff $T$ is a *logic* containing $\mathbf{GL}$ and closed under modus ponens and necessitation (where §2.2 defines a logic as a theory closed under uniform substitution).
- **Note**: The inclusion $\mathbf{GL} \subseteq \mathrm{PL}(T)$ does not force $T$ to be closed under uniform substitution.
- **Lean counterexample**: `gl_subset_PL_not_isLogic_counterexample` (`Papers/arxiv_2510_06696/ProvabilityInterp.lean`) shows that $T = \mathbf{GL} + p$ satisfies $\mathbf{GL} \subseteq \mathrm{PL}(T)$ while failing substitution closure ($T \vdash p$ yet $T \nvdash \bot$).
- **Formalized statement**: `gl_subset_PL_iff` (`Papers/arxiv_2510_06696/ProvabilityInterp.lean`) proves that $\mathbf{GL} \subseteq \mathrm{PL}(T)$ iff $T$ is a propositional *theory* containing all theorems of $\mathbf{GL}$ and closed under modus ponens and necessitation.

### 5. Non-uniqueness of conjunctive normal forms in the proof of Lemma `lem-cnf` (Appendix A, `K-seman.tex:2371-2375`)

- **Source proof step**: The proof of Lemma `lem-cnf` argues that classically equivalent formulas share the *same* conjunctive normal form.
- **Note**: The lemma statement itself is true, but classically equivalent formulas need not have identical finite sets of CNF phrases.
- **Lean counterexample & repaired proof**: `cnf_not_unique` (`Papers/arxiv_2510_06696/ProvabilityInterp.lean`) exhibits distinct classically equivalent finite phrase sets when $|P| \ge 2$, while `provInterp_iff_forall_propEval` and `provInterp_congr_of_derivesCL` prove Lemma `lem-cnf` directly via invariance of `ProvInterp` under classical equivalence.

## Source & Attribution

- **Title**: *Provability Models*
- **Author(s)**: Mojtaba Mojtahedi, Borja Sierra Miranda
- **Copyright**: Copyright © 2025 Mojtaba Mojtahedi, Borja Sierra Miranda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06696 (`arXiv:2510.06696v3`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository entry formalizes all definitions, lemmas, propositions, theorems, and corollaries of *Provability Models* (`arXiv:2510.06696`, compiled source `K-seman.tex`, submitted 2025-11-19), covering §§2–6 and Appendix A. All results are proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In §5.3 (`Papers/arxiv_2510_06696/InterpretabilityBases.lean`, `Papers/arxiv_2510_06696/InterpretabilityTabularity.lean`, and `Papers/arxiv_2510_06696/InterpretabilityFinitary.lean`), both the decidability part of Theorem `bases-ilm` (`decideILMGeneratedProvesAuto`/`decideILMGeneratedSatisfiesAuto`, computing the finite $\mathbf{ILM}_{|W|}$-representative set directly from `(W, ax)` via `generatedILMFinitaryReps`, together with `exists_deciders_generatedILMModel`, `decideILMGeneratedProves`/`decideILMGeneratedSatisfies`) and Theorem `completeness-ilm-finitary` (`completeness_ILM_finitary`) are formalized for arbitrary atom types `P` (using atom elimination `collapseM`/`existsOutS`/`forallOutS` to lift the finite-atom theorem `completeness_ILM_finitary_of_finite`). Across the entire formalization, only the two explicit finite-language local tabularity lemmas (`gl_local_tabularity` in `BasicLogics.lean` and `ilm_local_tabularity` in `Interpretability.lean`) assume `[Finite P]`, matching their statements in the source (`K-seman.tex:1522`).

Where a compiled source statement or proof step requires a sharper hypothesis or correction (see `## Formalization Notes`), both a compiling counterexample on genuine carriers and the amended theorem are formalized.

## Module Overview

### Shared Modal-Logic Prerequisites (`PaperLib/Logic/Modal/`)

- `PaperLib/Logic/Modal/NormalCompleteness.lean`: Classical propositional logic, normal unimodal systems $\mathbf{K}$, $\mathbf{K4}$, $\mathbf{S4}$, and finite Kripke completeness on `UnimodalFormula`.
- `PaperLib/Logic/Modal/ProvabilityCompleteness.lean`: Gödel–Löb logic $\mathbf{GL}$, finite irreflexive transitive tree completeness, finite-falsum characterization, and local tabularity of $\mathbf{GL}_n$.
- `PaperLib/Logic/Modal/Interpretability.lean`: Interpretability formulas $\mathcal{L}_{\triangleright}$, converse well-founded Veltman frames and models, Hilbert calculus $\mathbf{ILM}$, and soundness.
- `PaperLib/Logic/Modal/VeltmanCompleteness.lean`: Finite converse well-founded Veltman completeness for $\mathbf{ILM}$, finite-falsum characterization, and local tabularity of $\mathbf{ILM}_n$.
- `PaperLib/Logic/Modal/PolymodalSyntax.lean`: Polymodal language $\mathcal{L}_{\omega}$, classical Lindenbaum construction, and Japaridze's polymodal provability logic $\mathbf{GLP}$.

### Paper Formalization (`Papers/arxiv_2510_06696/`)

| Paper Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| §§2.2–2.3, §3 (Def. `Mixed-sem`) | `Papers/arxiv_2510_06696/Defs.lean` | `PropTheory`, `IsConverseWellFounded`, `IsTreeRel`, `cwf_depRel`, `ProvabilityPreModel`, `IsProvabilityModel`, `IsSubmodel`, `IsLIsomorphic`, `IsBiFinite` |
| §3 (Basic Logics & Strong Completeness) | `Papers/arxiv_2510_06696/BasicLogics.lean` | `lem1_kripke_to_provability`, `soundness_K`/`completeness_K`, `soundness_K4_*`/`completeness_K4`, `soundness_S4_*`/`completeness_S4`, `lem2_s4_equivalence`, `soundness_GL`, `finfals_GL`, `gl_local_tabularity`, `completeness_GL`, `strong_completeness_GL` |
| §4 (Construction & Finitary Completeness) | `Papers/arxiv_2510_06696/Construction.lean` | `IsPropositionalSkeleton`, `derivesCL_of_subst_box_injOn`, `preInterpolant`, `generatedModel`, `generatedModel_minimal`, `decideGeneratedProves`/`decideGeneratedSatisfies`, `completeness_GL_finitary`, §4 formalization notes counterexamples |
| §§5.1–5.2 ($\mathbf{ILM}$ Provability Models) | `Papers/arxiv_2510_06696/Interpretability.lean` | `ilm_models_sound_complete`, `finfals_ILM`, `ilm_local_tabularity`, `Preserves`, `ILMProvabilityPreModel`, `soundness_ILM`, `VeltmanUnravWorld`, `lem_unrav`, `completeness_ILM`, `veltman_cwf_omission_counterexample` |
| §5.3 ($\mathbf{ILM}$ Recursive Bases) | `Papers/arxiv_2510_06696/InterpretabilityBases.lean` | `generatedILMModel`, `generatedILMModel_isProvabilityModel`, `generatedILMModel_hasNec`, `generatedILMModel_isSubmodel`, `generatedILMModel_local_minimal`, `generatedILMModel_minimal` |
| §5.3 ($\mathbf{ILM}$ Tabularity & Atom Elimination) | `Papers/arxiv_2510_06696/InterpretabilityTabularity.lean` | `preInterpolantILM`, `ilmnRepsFinset`, `exists_mem_ilmnRepsFinset_equiv`, `existsOutS`, `forallOutS`, `collapseM`, `generatedILMFinitaryReps` |
| §5.3 ($\mathbf{ILM}$ Decidability & Finitary Completeness) | `Papers/arxiv_2510_06696/InterpretabilityFinitary.lean` | `decideILMGeneratedProves`/`decideILMGeneratedSatisfies`, `decideILMGeneratedProvesAuto`/`decideILMGeneratedSatisfiesAuto`, `exists_deciders_generatedILMModel`, `completeness_ILM_finitary`, `bases_ilm_no_minimum_counterexample` |
| §6 (Poly-Provability Models for $\mathbf{GLP}$) | `Papers/arxiv_2510_06696/Polymodal.lean` | `PolyProvabilityPreModel`, `IsGLPModel`, `glp_sound`, `canonicalGLPModel`, `glp_strong_completeness` |
| Appendix A (Provability Interpretations) | `Papers/arxiv_2510_06696/ProvabilityInterp.lean` | `Phrase`, `exists_cnf`, `ProvInterp`, `PL`, `provInterp_congr_of_derivesCL`, `gl_subset_PL_iff`, `gl_ne_PL`, Appendix A counterexamples |
