# Generalization of Variadic Structures with Binders: A Tool for Structural Code Comparison

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Baumgartner and Temur Kutsia,
*"Generalization of Variadic Structures with Binders: A Tool for Structural Code Comparison"*
(`arXiv:2509.25023`, 2025).

All definitions, transformation calculi, metatheorems (termination, soundness, completeness, and
rigid-alignment soundness/completeness), worked examples, and source-note witnesses are formalized
in `namespace Papers.arxiv_2509_25023` and verified unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Generalization of Variadic Structures with Binders: A Tool for Structural Code Comparison*
- **Author(s)**: Alexander Baumgartner, Temur Kutsia
- **Copyright**: Copyright © 2025 Alexander Baumgartner, Temur Kutsia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.25023 (`arXiv:2509.25023v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization directly reuses upstream library components rather than reimplementing them:

- `TauCeti.Algebra.GroupAction.FiniteSupportPerm` (`Equiv.Perm.finitary`): backs finite-support
  atom permutations `AtomPerm` in `Syntax.lean`.
- `CslibFrontier.Algorithms.Lean.EditDistance.LCS`
  (`Cslib.Algorithms.Lean.EditDistance.lcsLength`, `lcs`, `lcs_spec`, `length_le_lcsLength`):
  backs the longest common subsequence rigidity function `rlcs` and its maximality/equivariance
  proofs in `Rigid.lean`.
- `Mathlib`: finite sets (`Finset`), lists, lexicographic well-founded relations (`Prod.Lex`),
  equivalence relations, and transitive closures (`Relation.TransGen`, `Relation.ReflTransGen`).

## Module Architecture

Root entry module: `Papers/arxiv_2509_25023.lean` (re-exporting all 18 submodules below).

| Module | Contents |
| :--- | :--- |
| `Syntax.lean` | Nominal variadic terms, hedges, finite-support atom permutations (`AtomPerm`), swaps, disagreement sets (`ds`), atoms/variables, and substitutions (`Subst`). |
| `Freshness.lean` | Freshness contexts (`FreshCtx`), freshness derivation rules (`FreshTerm`, `FreshElem`, `FreshHedge`), minimal freshness contexts (`minFresh*`), and context instantiation (`instCtx`). |
| `AlphaEquiv.lean` | Alpha-equivalence (`AlphaEqTerm`, `AlphaEqElem`, `AlphaEqHedge`), terms-in-context (`TermInCtx`), Definitions 1–2 (`MoreGeneral`, `EquiGeneral`, `StrictlyMoreGeneral`, `IsGeneralization`, `IsLGG`, and `A`-based variants). |
| `VNAU.lean` | Anti-unification problems (`AUP`), states (`State`), variadic nominal anti-unification rules (`VNAUStep`, `VNAUDetStep`), lexicographic measure (`stateMeasure`), and **Theorem 1** (`vnau_termination`). |
| `Soundness.lean` | Reconstruction substitutions (`sigmaL`, `sigmaR`), state invariant (`StateInv`), **Lemma 1** (`vnau_state_invariant`), and **Theorem 2** (`vnau_soundness`). |
| `CompletenessPlan.lean` | Atomic decomposition plans (`Plan`, `Plan.Valid`), equivariance, and witness-hedge construction (`Plan.buildHedge`). |
| `CompletenessPhases.lean` | Multi-phase $\mathfrak{V}$ execution: plan execution (`vnau_executePlan_all`), narrowing (`vnau_narrow_all_terms`), and merging (`vnau_merge_tagged`). |
| `Completeness.lean` | Assembly of the phases into **Theorem 3** (`vnau_completeness`). |
| `Rigid.lean` | Head-symbol alignments (`IsAlignment`, `alignPieces`), rigidity functions (`RigidityFn`), LCS rigidity (`rlcs`, `rlcs_isMaximal`, `rlcs_isEquivariant`), and **Definition 3** (`NoConsecSusp`, `stripSusp`, `splitByRigid`, `IsRAlignedWith`, `IsRGeneralization`, `IsRLGG`). |
| `RigidRules.lean` | Rigid variadic nominal anti-unification calculus $\mathfrak{V}_\mathcal{R}$ (`VNAURStep`, `VNAURDetStep`) and termination (`vnaur_termination`). |
| `RigidSoundness.lean` | Stepwise invariant and general-generalization soundness (`vnaur_soundness`) for $\mathfrak{V}_\mathcal{R}$. |
| `RigidAlignedSoundness.lean` | Structural rigid-alignment soundness (`vnaur_rigid_soundness`) showing $\mathfrak{V}_\mathcal{R}$ outputs satisfy Definition 3. |
| `RigidCompletenessPlan.lean` | Rigid decomposition plans (`PlanR`, `PlanR.Valid`) and equivariance. |
| `RigidCompletenessExec.lean` | Phase 1 rigid plan execution (`vnaur_executePlan`) for $\mathfrak{V}_\mathcal{R}$. |
| `RigidCompleteness.lean` | Completeness of $\mathfrak{V}_\mathcal{R}$ (`vnaur_completeness`, `vnaur_completeness_rlcs`). |
| `RigidX.lean` | **Definition 4** (`NoConsecHVarSusp`, `IsRXXAlignedWith`, `IsRXXGeneralization`, `IsRXXLGG`), extended calculus $\mathfrak{V}_{\mathcal{R},x}$ with `Nar-H` (`VNAURXStep`, `VNAURXDetStep`), termination (`vnaurx_termination`), and soundness (`vnaurx_soundness`). |
| `Examples.lean` | Mechanized worked examples from Sections 3–6 and the minimum-length LCS rigidity filter `rlcsMinLen`. |
| `Witnesses.lean` | Public compiling counterexample theorems for the source notes below and joint non-vacuity headline witnesses (`witness_vnau_headline`, `witness_vnaur_headline`, `witness_vnaurx_headline`). |

## Paper-to-Lean Correspondence

All Lean declarations live in `namespace Papers.arxiv_2509_25023`.

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Sec. 3 (`main.tex:233-318`): Nominal variadic syntax, swaps, permutations, disagreement sets, substitutions | `AtomPerm`, `Var`, `Term`, `HedgeElem`, `Hedge`, `permActTerm`, `permActHedge`, `Subst`, `Subst.comp` | `Syntax.lean` |
| Sec. 3 (`main.tex:320-346`): Freshness rules, contexts, instantiation | `FreshCtx`, `FreshTerm`, `FreshElem`, `FreshHedge`, `RespectsCtx`, `instCtx` | `Freshness.lean` |
| Sec. 3 (`main.tex:348-375`): Alpha-equivalence (`≈`) | `AlphaEqTerm`, `AlphaEqElem`, `AlphaEqHedge`, `alphaEqTerm_refl`, `alphaEqTerm_symm`, `alphaEqTerm_trans` | `AlphaEquiv.lean` |
| Def. 1 (`def:more-general-relation`, `main.tex:376-382`): More general (`⪯`), equi-general (`≃`), strictly more general (`≺`) | `TermInCtx`, `MoreGeneral`, `EquiGeneral`, `StrictlyMoreGeneral`, `moreGeneral_refl`, `moreGeneral_trans` | `AlphaEquiv.lean` |
| Def. 2 (`main.tex:383-406`): Generalization, lgg, `A`-based generalization, `A`-based lgg | `IsGeneralization`, `IsABasedGeneralization`, `IsLGG`, `IsABasedLGG` | `AlphaEquiv.lean` |
| Sec. 3 (`main.tex:387-390`): Illustrative generalization chain and non-well-foundedness of `≺` | `ex_sec3_generalization_chain`, `moreGeneral_not_wellFounded` | `Examples.lean` |
| Sec. 4 (`main.tex:411-534`): Rules of $\mathfrak{V}$ (`Tri-T`, `Tri-H`, `Dec-T`, `Dec-H`, `Abs-T`, `Sol-T`, `Sol-H`, `Mer`, `Nar-T`) | `AUP`, `State`, `SolTCond`, `VNAUStep`, `VNAUDetStep`, `VNAUDerivPlus`, `IsFinalState` | `VNAU.lean` |
| Example (`ex:simple-two-lggs`, `main.tex:535-582`): Two derivations yielding distinct `A`-based lggs | `ex_simple_two_lggs_branch1`, `ex_simple_two_lggs_branch2` | `Examples.lean` |
| Example (`main.tex:583-614`): Equi-general terms-in-context `T ≃ U` | `ex_equi_general` | `Examples.lean` |
| **Theorem 1** (`thm:termination`, `main.tex:631-636`): Termination of $\mathfrak{V}$ | `stateMeasure`, `vnau_step_measure_lt`, `vnau_wellFounded`, `vnau_det_finite_branching`, `vnau_termination` | `VNAU.lean` |
| **Lemma 1** (`lem:state-invariant`, `main.tex:638-662`): Stepwise state invariant of $\mathfrak{V}$ | `sigmaL`, `sigmaR`, `StateInv`, `vnau_state_invariant` | `Soundness.lean` |
| **Theorem 2** (`thm:soundness`, `main.tex:663-678`): Soundness of $\mathfrak{V}$ | `vnau_soundness` | `Soundness.lean` |
| **Theorem 3** (`thm:completeness`, `main.tex:679-693`): Completeness of $\mathfrak{V}$ | `vnau_completeness` | `Completeness.lean` |
| Sec. 5 (`main.tex:907-920`): Alignments, rigidity functions, LCS rigidity $\mathcal{R}_{\mathrm{lcs}}$ | `IsAlignment`, `alignPieces`, `RigidityFn`, `IsMaximalRigidity`, `IsEquivariantRigidity`, `rlcs`, `rlcs_isMaximal`, `rlcs_isEquivariant` | `Rigid.lean` |
| **Definition 3** (`def:r-generalization`, `main.tex:921-951`): $\mathcal{R}$-generalization and $\mathcal{R}$-lgg | `NoConsecSusp`, `stripSusp`, `splitByRigid`, `IsRAlignedWith`, `IsRGeneralization`, `IsRLGG` | `Rigid.lean` |
| Sec. 5 (`main.tex:952-1005`): Rigid calculus $\mathfrak{V}_\mathcal{R}$ (`Dec-R`, `Sol-R`, plus shared rules) and termination | `VNAURStep`, `VNAURDetStep`, `IsFinalStateR`, `vnaur_termination` | `RigidRules.lean` |
| Sec. 5 (`main.tex:952-1005`): Soundness and rigid-alignment soundness of $\mathfrak{V}_\mathcal{R}$ | `vnaur_soundness`, `vnaur_rigid_soundness` | `RigidSoundness.lean`, `RigidAlignedSoundness.lean` |
| Sec. 5 (`main.tex:952-1005`): Completeness of $\mathfrak{V}_\mathcal{R}$ | `vnaur_completeness`, `vnaur_completeness_rlcs` | `RigidCompleteness.lean` |
| Sec. 5 (`main.tex:1006-1010`, `main.tex:1051`): Revisit of Example `ex:simple-two-lggs` under $\mathcal{R}_{\mathrm{lcs}}$ and minimum-length LCS filter | `ex_simple_two_lggs_branch1`, `rlcsMinLen` | `Examples.lean` |
| **Definition 4** (`def:rxx-generalization`, `main.tex:1061-1071`): $\mathcal{R}_{x,x}$-generalization and $\mathcal{R}_{x,x}$-lgg | `NoConsecHVarSusp`, `IsRXXAlignedWith`, `IsRXXGeneralization`, `IsRXXLGG` | `RigidX.lean` |
| Sec. 6 (`main.tex:1072-1097`): Rule `Nar-H`, extended calculus $\mathfrak{V}_{\mathcal{R},x}$, termination, soundness, and Section 6 example | `narHAUPs`, `VNAURXStep`, `VNAURXDetStep`, `vnaurx_termination`, `vnaurx_soundness`, `ex_sec6_narH` | `RigidX.lean`, `Examples.lean` |

## Formalization Notes

During formalization of `arXiv:2509.25023`, several minor edge-case formulations and
typographical slips in `main.tex` were refined to keep the metatheory unconditionally sound and
complete. Each literal formulation is accompanied by a compiling Lean witness under standard Lean
axioms.

1. **Blocked abstractions in rule `Sol-T` (`main.tex:486`, `arXiv:2509.25023`)**:
   The literal side condition of `Sol-T` (`LiteralSolTCond`) applies only when $r_1, r_2$ are
   suspensions or $\mathrm{head}(r_1) \neq \mathrm{head}(r_2)$. When $A = \{a, b\}$ and
   $\nabla = \emptyset$, consider the initial state $\{X : a.b \triangleq b.a\}; \emptyset; \emptyset; \mathrm{id}$
   and the $A$-based individual-variable generalization $G = \langle \emptyset, x \rangle$. Because
   `Abs-T` requires a jointly fresh atom $c \in A$ (which does not exist here) and literal `Sol-T`
   does not apply to two abstractions with equal head symbol, the only applicable rule on
   $X : a.b \triangleq b.a$ is `Dec-H`, which splits the hedge into length-2 hedges $(Y_1, Y_2)$ so
   no literal `VNAU` derivation can cover $G = \langle \emptyset, x \rangle$
   (`Papers.arxiv_2509_25023.literal_solT_completeness_counterexample`); moreover, an
   individual-variable AUP $y : a.b \triangleq b.a$ created by `Abs-T` is genuinely stuck under
   literal `Sol-T`. Our `SolTCond` adds the blocked-abstraction disjunct (two abstractions with no
   jointly fresh $c \in A$), matching the standard nominal anti-unification fallback; under
   `SolTCond`, `vnau_termination`, `vnau_soundness`, and `vnau_completeness` hold for all finite
   $A$. In `vnaur_rigid_soundness`, the absence of blocked-abstraction store entries is stated
   explicitly as `hnoBlocked` (which holds automatically whenever $A$ contains enough fresh atoms
   as recommended on `main.tex:409`).

2. **Well-formedness invariants in Lemma 1 (`lem:state-invariant`, `main.tex:638-643`, `arXiv:2509.25023`)**:
   The literal statement of Lemma 1 assumes only that every AUP in $P \cup S$ is generalized by
   $\langle \Gamma, \chi\sigma \rangle$, without stating the structural reachability invariants
   (distinct AUP variables, disjointness of $P$ and $S$, $\mathrm{dom}(\sigma) \cap \mathrm{vars}(P \cup S) = \emptyset$,
   well-sortedness, and freshness tracking). On a non-reachable state violating variable
   disjointness — such as $P = \{X_0 : a \triangleq a,\; X_1 : a \triangleq b\}$, $S = \emptyset$,
   $\Gamma = \emptyset$, $\sigma = \{X_1 \mapsto X_0\}$ — a single `Tri-T` step on $X_0$ yields
   $X_1\sigma' = a$, which does not generalize $a$ and $b$
   (`Papers.arxiv_2509_25023.literal_lemma1_counterexample`). In `Soundness.lean`, `StateInv`
   captures these reachability invariants, `stateInv_init` verifies them for `State.init`,
   `vnau_state_invariant` proves preservation across every step, and `vnau_soundness` (Theorem 2)
   requires no extra hypothesis.

3. **Target freshness context in "`\sigma` respects `\nabla`" (`main.tex:320-321`, `arXiv:2509.25023`)**:
   The literal wording writes $\nabla \vdash a_i \# \chi_i\sigma$ (checking freshness in the source
   context $\nabla_1$ rather than the target context $\nabla_2$). Under that literal reading, simple
   variable renaming fails to satisfy $\langle \{a \# x\}, x \rangle \preceq \langle \{a \# y\}, y \rangle$
   (`Papers.arxiv_2509_25023.literal_respects_renaming_counterexample`). Consistent with
   `main.tex:387` and `main.tex:606-613`, `MoreGeneral` uses the standard target-context condition
   $\forall (a, \chi) \in \nabla_1,\; \nabla_2 \vdash a \# \chi\sigma$.

4. **Freshness context in the Section 3 illustrative chain (`main.tex:387-388`, `arXiv:2509.25023`)**:
   For $T = \langle \emptyset, f(a, b, a, b) \rangle$, $U = \langle \emptyset, f(c, c) \rangle$, and
   $\nabla = \{b \# x, a \# X, c \# X\}$, the text notes $\langle \nabla, f(X, X) \rangle$ as a
   generalization of $T$ and $U$ with
   $\langle \nabla, f(X, X) \rangle \prec \langle \nabla, f(x, X, x, X) \rangle$. Because
   $a \# X, c \# X \in \nabla$ forbid instantiating $X$ with $(a, b)$ or $c$, $\langle \nabla, f(X, X) \rangle$
   is not a generalization of $T$ and $U$, whereas $\langle \emptyset, f(X, X) \rangle$ realizes
   the intended chain
   $\langle \emptyset, f(X, X) \rangle \prec \langle \nabla, f(x, X, x, X) \rangle \prec \langle \{d \# X\} \cup \nabla, f(x, X, x, X) \rangle$.
   Both facts are proved in `Papers.arxiv_2509_25023.ex_sec3_generalization_chain`.

5. **Notation and Definition 3/4 remarks (`main.tex:316`, `main.tex:921-951`, `arXiv:2509.25023`)**:
   - Line `main.tex:316` has the typographical slip $f(\tilde{s})\sigma = \tilde{s}\sigma$; `Syntax.lean`
     uses the standard recursive homomorphic clause $f(\tilde{s})\sigma = f(\tilde{s}\sigma)$.
   - In Definition 3 (`main.tex:921-951`), the empty-alignment base case ($\mathcal{R}(\mathrm{hseq}(\tilde s), \mathrm{hseq}(\tilde q)) = \emptyset$)
     admits the empty hedge or a single suspension (matching `ex:clone-detection-rigid` at
     `main.tex:1022-1039`), and `IsRAlignedWith` explicitly couples the aligning witness
     substitutions $(\sigma_1, \sigma_2)$ across all recursive subterms. Rigidity completeness
     (`vnaur_completeness`) assumes `IsEquivariantRigidity R` and rigid soundness
     (`vnaur_rigid_soundness`) assumes `IsMaximalRigidity R`; both properties are proved
     unconditionally for `rlcs` (`rlcs_isEquivariant`, `rlcs_isMaximal`).

6. **Minor syntactic typo repairs in `Abs-T` and `Sol-R` (`main.tex:478`, `main.tex:999`, `arXiv:2509.25023`)**:
   - In `Abs-T` (`main.tex:478`), the printed rule introduces a fresh hedge variable $Y$ in $c.Y$,
     whereas the term grammar $t ::= a \mid \pi \cdot x \mid a.t \mid f(\tilde{s})$ (`main.tex:245`)
     requires an individual term as the body of an abstraction. The formalization introduces a
     fresh individual variable $y : \mathrm{IVar}$ in $c.y$ and generalizes `Tri-T`, `Dec-T`,
     `Abs-T`, and `Sol-T` to operate over `χ : Var IVar HVar` (both individual and hedge
     variables).
   - In `Sol-R` (`main.tex:999`), the freshness side condition checks $\nabla \vdash a \# r_1 \wedge \nabla \vdash a \# r_2$
     (a typographical carryover from `Sol-T`); the formalization checks freshness of the AUP's
     actual hedges $\tilde{s}, \tilde{q}$.
