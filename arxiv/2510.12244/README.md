# Bilateral facial reduction: qualification-free subdifferential calculus and exact duality

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthew S. Scott, *"Bilateral facial reduction: qualification-free subdifferential calculus and exact duality"* (`arXiv:2510.12244v5`, `math.OC`, 2026).

## Source & Attribution

- **Title**: *Bilateral facial reduction: qualification-free subdifferential calculus and exact duality*
- **Author(s)**: Matthew S. Scott
- **Copyright**: Copyright © 2026 Matthew S. Scott (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12244 (`arXiv:2510.12244v5`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Dual subdifferential sign in Section 5.3 KKT conditions (`\label{loc:optimality_condition_for_the_exact_fr_dual.statement}`, `Longform_calculus_of_sub-differentials_output.tex:616-625`, `arXiv:2510.12244v5`)**:
  - **Compiled statement**: For proper l.s.c. convex functions $f : \mathbb{R}^n \to \bar{\mathbb{R}}$ and $g : \mathbb{R}^m \to \bar{\mathbb{R}}$, linear map $A \in \mathbb{R}^{m \times n}$, and $T_a := T_a(A\,\mathrm{dom}(f), \mathrm{dom}(g))$, the corollary states that $x \in \mathbb{R}^n$ is a minimizer of $\min_z (f(z) + g(Az))$ if and only if there exists $y \in \mathbb{R}^m$ such that $Ax \in \partial (g + \iota_{T_a})^*(y)$ and $A^T y \in \partial (f + \iota_{A^{-1}(T_a)})(x)$.
  - **Counterexample under standing hypotheses**: Taking $E = F = \mathbb{R}$, $A = \mathrm{id}_{\mathbb{R}}$, $f(x) = x^2 / 2$, and $g(w) = w$ gives finite-valued, proper, continuous (hence l.s.c.), convex functions with $T_a = \mathbb{R}$ and $A^{-1}(T_a) = \mathbb{R}$. The primal objective $x^2 / 2 + x$ attains its finite minimum $-1/2$ at $x = -1$, yet $(g + \iota_{T_a})^*(y) = g^*(y)$ has nonempty subdifferential only at $y = 1$ whereas $\partial (f + \iota_{A^{-1}(T_a)})(-1) = \{-1\}$, so no $y \in \mathbb{R}$ satisfies the printed system. Formalized in `Papers.arxiv_2510_12244.kkt_conditions_exact_dual_unrepaired_counterexample` and universally negated in `Papers.arxiv_2510_12244.not_kkt_conditions_exact_dual_unrepaired`.
  - **Sharp repair**: Replacing $y$ with $-y$ in the first inclusion yields $Ax \in \partial (g + \iota_{T_a})^*(-y)$ alongside $A^T y \in \partial (f + \iota_{A^{-1}(T_a)})(x)$, aligning with the exact dual objective sign in `\label{loc:exact_fenchel:rockafellar_dual.statement}` (`Longform_calculus_of_sub-differentials_output.tex:596`) and Rockafellar (*Convex Analysis*, Corollary 31.3.1), proved unconditionally in `Papers.arxiv_2510_12244.kkt_conditions_exact_dual`.

## Scope

All results are verified in Lean 4 (`v4.36.0`, `module` system) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and zero custom axioms or `megatheorem`s.

- **Formalized in `Papers.arxiv_2510_12244`**: every definition, lemma, proposition, theorem, corollary, and worked example compiled in `Longform_calculus_of_sub-differentials_output.tex` (Sections 1 and 3–7), together with the classical relative-interior separation and Fenchel–Rockafellar / Moreau–Rockafellar prerequisites promoted to reusable `PaperLib` leaves, an explicit counterexample and sharp repair for the Section 5.3 KKT sign divergence recorded in `## Formalization Notes`, and unconditional non-degenerate 2D witnesses in `Witnesses.lean`.
- **Silent tacit hypotheses**: in theorems involving $H_C(C \cap D)$ (`jointSupportingSubspace_eq_generatedSupportingSubspace`, `generatedSupportingSubspace_inter_eq`, `jointSupportingSubspace_eq_sup_generatedSupportingSubspace`, `jointSupportingSubspace_eq_span_sub_generatedFace`, and `intrinsicInterior_inter_affineJointSupportingSubspace_nonempty`), the nonemptiness hypothesis $(C \cap D).\mathrm{Nonempty}$ under which $H_C(S)$ is defined in the paper is made explicit.

## Module Map

| Module | Contents | Source Section |
| --- | --- | --- |
| `PaperLib/Analysis/Convex/RelativeInteriorSeparation.lean` | Rockafellar Thm 6.6 (`LinearMap.intrinsicInterior_image`) and Thm 11.3 (`Convex.exists_hyperplane_properly_separating_of_disjoint_intrinsicInterior`, `Convex.disjoint_intrinsicInterior_iff_exists_hyperplane_properly_separating`) | Classical prerequisites |
| `PaperLib/Optimization/Convex/RelativeInteriorDuality.lean` | Relative-interior qualification (`ConvexAnalysis.HasRelativeInteriorQualification`), strong Fenchel–Rockafellar duality (`fenchel_rockafellar_duality_of_relativeInterior`), Moreau–Rockafellar sum/chain rules, and attained conjugate infimal convolution | Classical prerequisites |
| `Papers/arxiv_2510_12244/Defs.lean` | Generated and exposed faces (`generatedFace`, `IsExposedFace`), supporting subspaces (`IsAffineSupportingSubspace`, `IsSupportingSubspaceAt`, `supportingSubspacesAt`), `generatedSupportingSubspace`, `jointSupportingSubspace`, `affineJointSupportingSubspace`, set and nested normal cones, separation, iterative bilateral reduction, and `CompositeConvexProgram` (reusing `Set.IsConvexFace` and `Optimization.normalCone`) | Sections 3, 4, 5, 6, 7 |
| `Papers/arxiv_2510_12244/LocalFaceLattice.lean` | Convex-face and supporting-subspace characterizations, relative-interior normal cone representativity, orthogonal characterization, nested normal induction of supporting subspaces, affine slice preservation, maximal nested normal chains, and structural induction | Section 6.1 |
| `Papers/arxiv_2510_12244/MinimalSupporting.lean` | Intersection closure and existence/uniqueness of `generatedSupportingSubspace`, face–subspace duality, normal-cone characterization of $H_C(S)$, Example "Mismatched nested normals" (`example_mismatched_nested_normals`, `example_mismatched_nested_normals_synchronized`), normal cone of $C - D$, decomposition and synchronized-chain characterization of $\mathcal{F}(C - D; 0)$, and $C \cap D - C \cap D \subseteq T(C, D)$ | Sections 4, 6.2, 6.3 |
| `Papers/arxiv_2510_12244/JointSubspace.lean` | Affine translation of $T_a(C, D)$, local normal cone separation equivalence, absence of separation and relative-interior qualification in $T_a(C, D)$, constrained nested normals, conical projections, $H_C(C \cap D)$, $T_a \cap C = F_C(C \cap D)$, $T = H_C + H_D$, $\mathrm{span}(F_C - F_D)$, $\mathrm{aff}(F_C \cup F_D)$, and finite-step termination of bilateral facial reduction | Sections 4, 7.1, 7.2, 7.3 |
| `Papers/arxiv_2510_12244/MainResults.lean` | Recovery of classical results, localized subdifferential sum rule, normal cone of intersection (`normalCone_inter_eq_localized`), localized chain rules (linear maps and matrices), attained infimal convolution, strong consistency, exact Fenchel–Rockafellar dual, repaired KKT conditions (plus sign counterexample), and Section 1 `negSqrtRay`/`nonposIndicator` resolution | Sections 1, 5 |
| `Papers/arxiv_2510_12244/Witnesses.lean` | Point nested normal cone bridge, proper separation bridges, dual minimization form, universal KKT counterexample negation, complete Section 1 naive sum-rule failure witness, and non-degenerate 2D composite convex program witness | Sections 1, 4, 5, 6.1 |
| `Papers/arxiv_2510_12244.lean` | Umbrella re-export | — |
