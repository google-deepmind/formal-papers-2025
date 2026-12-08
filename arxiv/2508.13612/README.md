# A Formalization of the Reversible Concurrent Calculus $\mathrm{CCSK}^{\mathrm{P}}$ (`arXiv:2508.13612v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Gabriele Cecilia, *A Formalization of the Reversible Concurrent Calculus $\mathrm{CCSK}^{\mathrm{P}}$ in Beluga* (`arXiv:2508.13612v1`, EPTCS 425, 2025, pp. 55–72).

## Source & Attribution

- **Title**: *A Formalization of the Reversible Concurrent Calculus $\mathrm{CCSK}^{\mathrm{P}}$ in Beluga*
- **Author(s)**: Gabriele Cecilia (School of Computer & Cyber Sciences, Augusta University)
- **Source**: [https://arxiv.org/abs/2508.13612](https://arxiv.org/abs/2508.13612) (formalized version: [`arXiv:2508.13612v1`](https://arxiv.org/abs/2508.13612v1), 2025-08-19); published in *Proceedings 18th Interaction and Concurrency Experience (ICE 2025)*, EPTCS 425, 2025, pp. 55–72, DOI: [10.4204/EPTCS.425.5](https://doi.org/10.4204/EPTCS.425.5)
- **Copyright**: Copyright © 2025 Gabriele Cecilia (retained by the original author under CC BY 4.0)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without warranties of any kind, subject to the disclaimer of warranties and limitation of liability in Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2508_13612.lean` and `Papers/arxiv_2508_13612/*.lean`) and accompanying `README.md` documentation are an AI-generated Lean 4 adaptation and translation of the mathematical definitions, operational semantics, causality relations, and theorems presented in the source paper. No endorsement by, or affiliation with, the original author or editors is implied.

## Mathematical Scope

- **Scope**: Covers all definitions, operational semantics rules, examples, auxiliary properties, and main theorems of Sections 2 and 3 of `arXiv:2508.13612v1` in `namespace Papers.arxiv_2508_13612`, parameterized polymorphically over an arbitrary channel-name type `N`:
  - Process syntax (`Process`), defined as the quotient of raw syntax trees modulo capture-avoiding $\alpha$-equivalence on channel restriction $\nu a.\,P$ (`Process.nu_alpha`, `Process.nu_alpha_unused`), together with free names (`Process.IsFree`), name swapping (`Process.swap`), active key sets (`Process.keys`), standardness (`Process.IsStd`), and key erasure (`Process.toStd`).
  - Both the string-based canonical grammar of proof keyed labels ($\mathsf{L}_{\mathsf{K}}^{\mathsf{P}}$, `CanonicalProofLabel`) from Section 2.2 and the incremental Beluga-style representation (`ProofLabel` + `ProofLabel.IsValid`) from Section 3.2, together with their label- and key-preserving equivalence (`validProofLabelEquivCanonical`).
  - Forward, backward, and combined proved transitions (`FStep`, `BStep`, `Step`, `Transition`), $\alpha$-equivariance under name swapping (`FStep.swap`, `BStep.swap`, `Step.swap`, `Path.swap`, `nu_alpha_pref_eq`, `alpha_path_nu`, `alpha_realises_sync`), the involutive loop operator (`fstep_iff_bstep`, `Transition.rev`, `Transition.rev_rev`), multi-step paths (`Path`), reachability (`Process.IsReachable`), origin uniqueness (`Process.origin_unique`), origin characterizations of paths and connected transitions (`path_iff_toStd_eq`, `Transition.Connected.toStd_eq`), and proof-label realisation (`Process.Realises`, `Process.StronglyRealises`, `exists_process_realises`, `CanonicalProofLabel.exists_process_realises`).
  - Causality relations on proof labels — connectivity (`ProofLabel.Conn`, $\curlyvee$), dependence (`ProofLabel.Dep`, $\otimes$), and independence (`ProofLabel.Indep`, $\iota$) — together with name-swap invariance, symmetry, irreflexivity of independence (`ProofLabel.Indep.irrefl`), and complementarity (`ProofLabel.Indep.conn`, `ProofLabel.Dep.conn`, `ProofLabel.not_dep_and_indep`, `ProofLabel.Conn.xor_indep_dep`, and canonical counterparts on `CanonicalProofLabel`).
  - The bidirectional characterization between connected transitions and connected proof labels (`Transition.Connected.conn`, `Transition.Connected.conn_of_isReachable`, `ProofLabel.Conn.exists_fstep_max_one_step`, `ProofLabel.Conn.exists_fstep_connected`, `ProofLabel.Conn.exists_connected_transitions`, `ProofLabel.conn_iff_exists_connected_transitions`, `CanonicalProofLabel.conn_iff_exists_connected_transitions`, and the $\alpha$-equivalence witness `alpha_transitions_connected`).
  - Note on Beluga meta-encoding prose: Section 3 discusses LF/Beluga implementation syntax (HOAS context schemas and totality pragmas); the mathematical content of Section 3 — incremental `ProofLabel`, `IsValid`, the adequacy bijection to `CanonicalProofLabel`, the refined reachability statements, and the two-stage forward-transition proof strategy (`MaxOneStep` and `exists_fstep_connected`) — is formalized directly in Lean 4.
- **Formalization notes**: `None.` (see `## Formalization Notes`). Notice that `Transition.Connected.conn` holds unconditionally for all connected transitions via structural induction on `Process.toStd`, strictly generalizing the reachable-process restriction in Section 3.3.2 (`Transition.Connected.conn_of_isReachable`).

## Section-to-Module Mapping

- Umbrella module: [`Papers/arxiv_2508_13612.lean`](Papers/arxiv_2508_13612/) (`'Papers.arxiv_2508_13612'`).

| Module | Source section (`arXiv:2508.13612v1`) | Key Lean declarations (`Papers.arxiv_2508_13612.*`) |
|:--- |:--- |:--- |
| [`Labels.lean`](Papers/arxiv_2508_13612/Labels.lean) | §2.1–2.2 (labels & proof labels), §3.1–3.2 (`valid` & adequacy) | `Key`, `ActionLabel`, `Label`, `Label.IsCompl`, `Label.swap`, `ProofLabel`, `ProofLabel.label`, `ProofLabel.key`, `ProofLabel.IsValid`, `ProofLabel.swap`, `PathSym`, `CanonicalProofLabel`, `validProofLabelEquivCanonical` |
| [`Syntax.lean`](Papers/arxiv_2508_13612/Syntax.lean) | §2.1 ($\alpha$-quotiented process syntax), §3.1 | `Process`, `Process.keys`, `Process.IsStd`, `Process.toStd`, `Process.IsFree`, `Process.swap`, `Process.nu_alpha`, `Process.nu_alpha_unused` |
| [`Semantics.lean`](Papers/arxiv_2508_13612/Semantics.lean) | §2.2 (Fig. 2, Example 1, paths, origins, loop property), §2.3 (`lem:path-origin`, `lem:connected-origin`, `def:real`, `lem:realis`), §3.2, §3.3.2 (structural path & realisation lemmas) | `FStep`, `BStep`, `fstep_iff_bstep`, `Step`, `Step.swap`, `Transition`, `Transition.rev_rev`, `Path`, `Process.IsReachable`, `Process.origin_unique`, `path_iff_toStd_eq`, `Transition.Connected`, `Transition.Connected.toStd_eq`, `Process.Realises`, `Process.StronglyRealises`, `exists_process_realises`, `CanonicalProofLabel.exists_process_realises`, `fstep_exampleOne`, `bstep_exampleOne`, `not_isReachable_dup_key`, `not_isReachable_deadlock`, `not_path_par_same_key`, `nu_alpha_pref_eq`, `alpha_path_nu`, `alpha_realises_sync` |
| [`Causality.lean`](Papers/arxiv_2508_13612/Causality.lean) | §2.2 (Fig. 3, Example 2), §2.3 (`thm:compl`), §3.2 (symmetry & irreflexivity), §3.3.1 | `ProofLabel.Conn`, `ProofLabel.Dep`, `ProofLabel.Indep`, `ProofLabel.Conn.symm`, `ProofLabel.Dep.symm`, `ProofLabel.Indep.symm`, `ProofLabel.Indep.irrefl`, `ProofLabel.Indep.conn`, `ProofLabel.Dep.conn`, `ProofLabel.not_dep_and_indep`, `ProofLabel.Conn.xor_indep_dep`, `CanonicalProofLabel.Conn.xor_indep_dep`, `indep_exampleTwo`, `dep_exampleTwo` |
| [`Connectivity.lean`](Papers/arxiv_2508_13612/Connectivity.lean) | §2.3 (`thm:conn`), §3.3.2 (`thm:rev-conn`, Fig. 6 base & general strategies) | `conn_of_toStd_eq`, `StepConnected.conn`, `Transition.Connected.conn`, `Transition.Connected.conn_of_isReachable`, `MaxOneStep`, `ProofLabel.Conn.exists_fstep_max_one_step`, `ProofLabel.Conn.exists_fstep_connected`, `ProofLabel.Conn.exists_connected_transitions`, `ProofLabel.conn_iff_exists_connected_transitions`, `CanonicalProofLabel.conn_iff_exists_connected_transitions`, `invalidSync_conn_without_transitions`, `restrictedSync_connected_dep_and_indep`, `alpha_transitions_connected` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2508_13612'
```

## Related formalizations

- **Companion Rocq/Coq/Twelf/Abella/Beluga formalization (Gabriele Cecilia)** ([https://github.com/CinRC/A-Beluga-Formalization-of-CCSKP](https://github.com/CinRC/A-Beluga-Formalization-of-CCSKP)) — Original Rocq/Coq/Twelf/Abella/Beluga formalization referenced in arXiv:2508.13612; this Lean 4 package is an independent AI-generated formalization from the paper.
