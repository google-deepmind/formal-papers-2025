# A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems (`arXiv:2506.03974`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Clément Elvira, Théo Guyard, and Cédric Herzet,
*A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary Material*
(`arXiv:2506.03974`, `math.OC`, 2025).

## Formalization Notes

**Paper**: Clément Elvira, Théo Guyard, and Cédric Herzet, *A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary Material*, `arXiv:2506.03974` (2025), https://arxiv.org/abs/2506.03974.

None.

## Source & Attribution

- **Title**: *A Generic Branch-and-Bound Algorithm for $\ell_0$-Penalized Problems with Supplementary Material*
- **Author(s)**: Clément Elvira, Théo Guyard, Cédric Herzet
- **Copyright**: Copyright © 2025 Clément Elvira, Théo Guyard, Cédric Herzet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03974 (`arXiv:2506.03974v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, blanket assumptions `(H0)` and `(H1)–(H5)`, key parameters
$(\beta, \tau, \mu, \kappa)$, numbered propositions, lemmas, and corollaries, branch-and-bound node
reformulations, convex and Fenchel–Rockafellar dual relaxations, pruning soundness results, and
closed-form penalty instantiations from the compiled manuscript
(`ex_article.tex`, Sections 1–4, Table 1, Figure 1, and
Appendices A–G) are formalized inside `namespace Papers.arxiv_2506_03974` (building on reusable
variational analysis modules in `PaperLib/Optimization/VariationalAnalysis/`) and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical solver timing
experiments, dataset benchmarks, cross-validation grid calibration, and external MIP solver
configurations in Section 5 (`sections/numerics.tex`) and Appendix H (`sections/supp-numerics.tex`)
are numerical implementation material outside the scope of formal proof.

## Module Map

- **`Papers/arxiv_2506_03974.lean`**: top-level umbrella module re-exporting all submodules.
- **`Papers/arxiv_2506_03974/Definitions.lean`** (Sections 1–2, Appendix B): scalar $\ell_0$-norm
  `l0Norm`, regularizer `regFun`, biconjugate wrapper `biconjugate`, blanket assumptions
  `DataFitAssumptions` `(H0)` and `IsZeroMinimized` `(H1)`, key parameters `pertDomBound` ($\beta$),
  `pertSlope` ($\tau$), `pertLimit` ($\mu$), and `pertRightSlope` ($\kappa$), and Lemma B.1 plus
  Corollaries B.1–B.8 and Lemmas B.2–B.3 on nonnegativity, properness, $\Gamma_0$ membership,
  domain positivity, continuity, radial monotonicity, and evenness.
- **`Papers/arxiv_2506_03974/Parameters.lean`** (Appendices C and D): Lemma C.1 on the identically
  zero penalty case, Lemmas C.2–C.3 characterizing $\mathrm{dom}\,h^\star$ via $\beta$,
  Propositions C.1–C.2 proving finiteness and domain attainment of $\tau$, Lemma C.4 and
  Proposition C.3 proving $\mu \in \partial h^\star(\tau)$, $0 < \tau < \beta$,
  $h(\mu) = \tau\mu - \lambda$ (when $\mu < +\infty$), and $\mu > 0$, and Lemma D.1 establishing
  the strict level-set partition of $(0, \beta)$ for $h^\star$.
- **`Papers/arxiv_2506_03974/Conjugate.lean`** (Section 4.2, Appendix E): Propositions 4.4–4.6 and
  Corollary E.1 giving closed-form expressions for $g^\star(z) = [h^\star(z) - \lambda]_+$,
  $\mathrm{dom}\,g^\star = \mathrm{dom}\,h^\star$, $\{z : g^\star(z) = 0\} = [-\tau, \tau]$,
  $\partial g^\star$, and $\mathrm{prox}_{\gamma g^\star}$.
- **`Papers/arxiv_2506_03974/Biconjugate.lean`** (Section 4.1, Appendix F): Propositions 4.1–4.3
  establishing $\mathrm{dom}\,g^{\star\star} = \mathrm{dom}\,h$, the tightest lower-semicontinuous
  convex minorant property of $g^{\star\star}$, and the closed-form expressions for
  $g^{\star\star}$, $\partial g^{\star\star}$, and $\mathrm{prox}_{\gamma g^{\star\star}}$ in terms
  of $(\tau, \mu, \kappa)$.
- **`Papers/arxiv_2506_03974/NodeDefs.lean`** (Section 3): node feasible sets `nodeRegion`
  ($\mathcal{X}^\nu$), coordinate penalties `nodeRegFun` ($g_i^\nu$), node objectives `nodeObjFun`
  ($F^\nu$) and infima `nodeInf` ($p^\nu$), convexified coordinate penalties `nodeRelaxRegFun`
  ($\tilde{g}_i^\nu$), relaxed objectives `nodeRelaxObjFun` ($\tilde{F}^\nu$) and infima
  `nodeRelaxInf` ($r^\nu$), and Fenchel–Rockafellar dual objectives `nodeDualObj` and suprema
  `nodeDualSup` ($d^\nu$).
- **`Papers/arxiv_2506_03974/NodeProblem.lean`** (Section 3.2, Appendix G): Lemma G.1 on
  properness, lower semicontinuity, coercivity, and leaf-node convexity of $F^\nu$, global and node
  minimizer existence (`exists_isMinOn_globalObjFun`, `exists_isMinOn_nodeObjFun`), Lemma G.2
  comparing refined node objectives, and Proposition 3.1 (`nodeInf_eq_min_nodeObjFun`,
  `nodeInf_eq_iInf_nodeObjFun`).
- **`Papers/arxiv_2506_03974/NodeRelaxation.lean`** (Sections 3.1–3.3, Appendix G): coordinate-wise
  biconjugate identity $(g_i^\nu)^{\star\star} = \tilde{g}_i^\nu$ (`biconjugate_nodeRegFun_eq`),
  convexity, coercivity, and minimizer attainment for $\tilde{F}^\nu$
  (`exists_isMinOn_nodeRelaxObjFun`), dual conjugate formula (`fenchelConjugate_nodeRelaxRegFun_eq`),
  weak duality $d^\nu \le r^\nu \le p^\nu$ (`nodeDualSup_le_nodeRelaxInf`, `nodeDualSup_le_nodeInf`),
  and exact, relaxed, and dual early-stopping pruning theorems (`pruning_of_lt_nodeInf`,
  `pruning_of_relaxed_bound`, `pruning_of_lt_nodeRelaxInf`, `pruning_of_lt_nodeDualObj`).
- **`Papers/arxiv_2506_03974/PenaltyInstances.lean`** (Section 1, Table 1 Rows 1–2, Figure 1):
  least-squares loss `leastSquaresLoss` satisfying `(H0)` and its Fenchel conjugate, together with
  `bigMPenalty`, `quadPenalty`, and `absPenalty` satisfying `(H1)–(H5)`, their closed-form
  $(\tau, \mu, \kappa)$ parameters, closed-form biconjugates `(6a)` and `(6b)`, and joint root-node
  relaxations.
- **`Papers/arxiv_2506_03974/TableExamples.lean`** (Section 1, Table 1 Rows 3–7): `(H1)–(H5)`,
  Fenchel conjugates, and closed-form $(\tau, \mu, \kappa)$ for `powerPenalty` ($p > 1$),
  `elasticNetPenalty`, `boxAbsPenalty`, and both regimes ($\lambda < \frac{\sigma}{2} M^2$ and
  $\lambda \ge \frac{\sigma}{2} M^2$) of `boxQuadPenalty`.
- **`## Formalization Notes`**: formalization notes record (`None.`).

### Supporting Reusable Modules

- **`PaperLib/Optimization/VariationalAnalysis/OneDimSubdifferential.lean`**: extended-real
  difference quotients and one-sided directional derivatives on $\mathbb{R}$, subdifferential
  interval characterizations across $\mathrm{dom}\,\varphi$ and $\mathrm{int}(\mathrm{dom}\,\varphi)$,
  endpoint ray geometry, interior boundedness criterion, effective-domain continuity in
  $\Gamma_0(\mathbb{R})$, and punctured-infimum invariance (generalizing Appendix A).
- **`PaperLib/Optimization/VariationalAnalysis/OriginConjugate.lean`**: origin normalization,
  nonnegativity, and even symmetry of Legendre–Fenchel conjugates, radial monotonicity and strict
  monotonicity on $[0, +\infty) \cap \mathrm{dom}\,\psi$, positive conjugate effective domains on
  $\mathbb{R}$, line-segment right-continuity in $\Gamma_0(E)$, and coercive Weierstrass attainment
  on finite-dimensional normed spaces.
