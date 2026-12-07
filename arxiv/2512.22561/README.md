# Robust Generalized $S$-Procedure (`arXiv:2512.22561v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Robust generalized S-Procedure** by N. Dinh, M. A. Goberna, D. H. Long,
and M. Volle (`arXiv:2512.22561v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) over `Mathlib` and `TauCeti`.

> **Source statement note (`arXiv:2512.22561v1`):** The converse direction of **Theorem 2.3**
> (`thm:2-1`, `2025_03_25_Robust_generalized_S-procedure_DLGV_.tex:394`) does not hold as
> stated in general and is disproved under all standing paper hypotheses by the public
> standard-Lean-axioms theorem
> `Papers.arxiv_2512_22561.not_iff_iInter_epigraphProj_affineSplitFamily` (see
> [Formalization Notes](#formalization-notes)); its exact repaired characterization is proved in
> `Papers.arxiv_2512_22561.isValidRobustSProcedure_iff_notMem_sdiff_epigraphProj_iSup`, and all
> downstream results in Sections 2–4 hold and are formalized in full.

## Source & Attribution

- **Title**: *Robust generalized S-Procedure*
- **Authors**: N. Dinh (Nguyen Dinh), M. A. Goberna, D. H. Long, and M. Volle
- **Copyright**: Copyright © 2025 N. Dinh, M. A. Goberna, D. H. Long, and M. Volle (retained under
  CC BY 4.0)
- **Source**: https://arxiv.org/abs/2512.22561 (`arXiv:2512.22561v1`, posted 2025-12-27; preprint
  formatted for *Vietnamese Journal of Mathematics*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" and "as-available" without
  representations or warranties of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files (`Papers/arxiv-2512.22561.lean` and
  `Papers/arxiv-2512.22561/*.lean`) and companion `README.md` (`## Formalization Notes`) are an
  AI-generated formalization adapted from the source preprint, translating its definitions, theorem
  statements, and proofs into Lean 4 (including a public counterexample and exact repair for Theorem
  2.3; see [Formalization Notes](#formalization-notes)). No endorsement by, or affiliation with,
  the original authors or copyright holders is implied.

## Formalization Notes

### Theorem 2.3 (`thm:2-1`, `2025_03_25_Robust_generalized_S-procedure_DLGV_.tex:394`, `arXiv:2512.22561v1`)

Given an arbitrary decision set $X$, a locally convex Hausdorff topological vector space $Y$, an
uncertainty set $U$, and Rockafellians $F_u \colon X \times Y \to \overline{\mathbb{R}}$ ($u \in U$),
Theorem 2.3 (`2025_03_25_Robust_generalized_S-procedure_DLGV_.tex:394–403`, `arXiv:2512.22561v1`)
states that validity of the robust $S_{\{F_u\}_{u \in U}}$-procedure is equivalent to
$$(0_Y, -1) \notin \left[\bigcap_{u \in U} \overline{\mathrm{co}}\left(\mathbb{R}_+ \mathcal{F}_u\right)\right]
  \setminus \left[\mathbb{R}_+ \bigcap_{u \in U} \mathcal{F}_u\right],$$
where $\mathcal{F}_u = \{(y, r) \in Y \times \mathbb{R} : \exists x \in X,\; F_u(x, y) \le r\}$.

In both directions of the proof (`2025_03_25_Robust_generalized_S-procedure_DLGV_.tex:414–419` and
`437–446`), setting $G := \sup_{u \in U} F_u$, the text writes
$\mathcal{G} = \bigcap_{u \in U} \mathcal{F}_u$, where
$\mathcal{G} = \{(y, r) \in Y \times \mathbb{R} : \exists x \in X,\; G(x, y) \le r\}$.
Unfolding $G(x, y) = \sup_{u \in U} F_u(x, y)$ gives:

- $(y, r) \in \mathcal{G} \iff \exists x \in X,\; \forall u \in U,\; F_u(x, y) \le r$, whereas
- $(y, r) \in \bigcap_{u \in U} \mathcal{F}_u \iff \forall u \in U,\; \exists x_u \in X,\; F_u(x_u, y) \le r$.

Because a single $x \in X$ must work simultaneously for all $u \in U$ in $\mathcal{G}$, only the
one-sided inclusion $\mathcal{G} \subseteq \bigcap_{u \in U} \mathcal{F}_u$ holds in general
(`Papers.arxiv_2512_22561.epigraphProj_iSup_subset_iInter`). When $|U| \ge 2$, replacing
$\mathcal{G}$ by $\bigcap_{u \in U} \mathcal{F}_u$ enlarges the subtracted set
$\mathbb{R}_+ \bigcap_{u \in U} \mathcal{F}_u$:

1. **Unconditional forward direction `(i) ⟹ (ii)`**: proved in
   `Papers.arxiv_2512_22561.IsValidRobustSProcedure.notMem_sdiff_iInter_epigraphProj`.
2. **Counterexample to the converse `(ii) ⟹ (i)`**: on $X = \mathbb{R}$, $Y = \mathbb{R}$ (both
   locally convex Hausdorff topological vector spaces), $U = \mathrm{Fin}\,2$, the continuous affine
   family $F_0(x, y) = x$, $F_1(x, y) = 1 - x$ (`Papers.arxiv_2512_22561.affineSplitFamily`)
   satisfies $F_0, F_1 \in \Gamma(\mathbb{R} \times \mathbb{R})$
   (`Papers.arxiv_2512_22561.isProperConvexLsc_affineSplitFamily`) and
   $\mathcal{F}_0 = \mathcal{F}_1 = \mathbb{R} \times \mathbb{R}$
   (`Papers.arxiv_2512_22561.epigraphProj_affineSplitFamily`), so condition `(ii)` holds
   (`Papers.arxiv_2512_22561.notMem_sdiff_iInter_affineSplitFamily`), while $(\mathfrak{A})$ holds
   (`Papers.arxiv_2512_22561.stmtRobA_affineSplitFamily`) and $(\mathfrak{B})$ fails
   (`Papers.arxiv_2512_22561.not_stmtRobB_affineSplitFamily`), disproving the stated equivalence
   in `Papers.arxiv_2512_22561.not_iff_iInter_epigraphProj_affineSplitFamily`.
3. **Sharp repaired equivalence**: replacing $\bigcap_{u \in U} \mathcal{F}_u$ by
   $\mathcal{G} = \mathrm{epigraphProj}(\sup_{u \in U} F_u)$ yields an exact unconditional
   equivalence (`Papers.arxiv_2512_22561.isValidRobustSProcedure_iff_notMem_sdiff_epigraphProj_iSup`),
   and whenever $\mathcal{G} = \bigcap_{u \in U} \mathcal{F}_u$ (in particular when $|U| = 1$,
   `Papers.arxiv_2512_22561.epigraphProj_iSup_eq_iInter_of_unique`), the literal equivalence holds
   (`Papers.arxiv_2512_22561.isValidRobustSProcedure_iff_notMem_sdiff_iInter_of_epigraphProj_eq`).
   Accordingly, Corollaries 2.4–2.5 (singleton $U$) and all results in Sections 3–4 (Theorem 3.1,
   Corollary 3.2, Lemma 4.1, Theorem 4.2, Corollary 4.3) are unaffected and formalized in full.

## Mathematical Scope

This formalization covers all sound definitions, lemmas, propositions, theorems, corollaries, and
remarks in Sections 1–4 of `arXiv:2512.22561v1` under standard Lean axioms, with zero `sorry`s,
zero external `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Carriers and duality**: Decision spaces $X$ and perturbation spaces $Y$ are modeled at their
  natural `Mathlib` / `TauCeti` generality (arbitrary types $X$ in Section 2, real topological
  modules / locally convex topological vector spaces in Sections 2–4, generalizing the paper's
  Hausdorff assumption where `T2Space` is unneeded), with extended-real values in `EReal`,
  weak*-equipped continuous duals `WeakDual ℝ X` and `WeakDual ℝ Y`, and Legendre–Fenchel
  conjugation built on `TauCeti.fenchelConjugate`.

## Module Structure & Section Mapping

| Source section (`arXiv:2512.22561v1`) | Lean 4 module | Contents |
| :--- | :--- | :--- |
| Umbrella | `Papers/arxiv-2512.22561.lean` | Public re-export of all paper modules |
| Section 1 (`sec:1`, lines 90–289) & shared definitions | `Papers/arxiv-2512.22561/Defs.lean` | Epigraphs (`realEpigraph`, `effectiveDomain`, `epigraphProj`), cones (`posCone`, `nonnegCone`), relative closedness (`IsClosedRegarding`, `IsClosedConvexRegarding`), deterministic and robust $S$-procedures (`StmtDetA`, `StmtDetB`, `IsValidSProcedure`, `StmtRobA`, `StmtRobB`, `IsValidRobustSProcedure`), weak*-dual pairings and conjugates, $p$, $q$, $\mathcal{F}^\#$, $\Gamma(X)$ (`IsProperConvexLsc`), `realGraph`, and right-hand-side $S$-procedures |
| Shared convex/conjugate calculus | `Papers/arxiv-2512.22561/ConjugateCalculus.lean` | Epigraph, cone, relative-closedness, weak*-dual conjugation, Rockafellian biconjugation, $\Gamma(X)$ Fenchel–Moreau, real graph, and $S$-procedure reduction identities |
| Section 2 (lines 290–506): Lemma 2.1, Lemma 2.2, Theorem 2.3, Corollaries 2.4–2.5 | `Papers/arxiv-2512.22561/Primal.lean` | Cone characterizations of $(\mathbb{A})$ (`tfae_stmtDetA_epigraphProj`) and $(\mathbb{B})$ (`stmtDetB_iff_notMem_closure_convexHull_nonnegCone`), repaired and conditional primal characterizations of $S_{\{F_u\}_{u \in U}}$-validity, counterexample `affineSplitFamily`, deterministic corollaries (`isValidSProcedure_iff_isClosedConvexRegarding`, `isValidSProcedure_iff_isClosedRegarding_of_convex_closure`), and positive witness `witnessPrimal` |
| Section 3 (lines 516–566): Conjugate & epigraph calculus | `Papers/arxiv-2512.22561/DualCalculus.lean` | Identities for $q^\ast$, $\mathrm{dom}\,q^\ast$, and $\mathrm{epi}\,q^{\ast\ast} = \overline{\mathrm{co}}\,\mathcal{F}^\#$, plus dual reformulations of $(\mathfrak{A})$, $(\mathfrak{B})$, $(\mathfrak{A}^{\ast\ast})$, and $(\mathfrak{B}^{\ast\ast})$ |
| Section 3 (lines 567–653): Theorem 3.1, Corollary 3.2, Remark 1 | `Papers/arxiv-2512.22561/Dual.lean` | Robust and deterministic dual equivalences (`tfae_isValidRobustSProcedure_dual`, `tfae_isValidSProcedure_dual`), biconjugate sufficiency lemmas, and joint witness `witnessRobustFamily_joint_nonvacuity` |
| Section 4 (lines 655–797): Lemma 4.1, Theorem 4.2, Corollary 4.3, Remark 2 | `Papers/arxiv-2512.22561/RightHandSide.lean` | Converse implications $(\mathfrak{B}_h) \Longrightarrow (\mathfrak{A}_h)$ and $(\mathbb{B}_h) \Longrightarrow (\mathbb{A}_h)$ on $\Gamma(X)$, robust and deterministic right-hand-side dual characterizations (`isValidRobustSProcedureRHS_of_inf_sub_eq_and_isClosedConvexRegarding`, `isValidSProcedureRHS_of_inf_sub_eq_and_isClosedRegarding`), and biconjugate sufficiency lemmas |
| Section 4 non-vacuity witnesses | `Papers/arxiv-2512.22561/RightHandSideWitness.lean` | Intended-domain joint non-vacuity witnesses `witnessRHS`, `witnessRHSFamily`, `witnessRHSFamily_joint_nonvacuity`, and `witnessRHS_det_joint_nonvacuity` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2512_22561'
```
