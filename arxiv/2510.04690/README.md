# Formalization of *Indeterminate Jacobi operators II* (`arXiv:2510.04690v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Indeterminate Jacobi operators II*
- **Author(s)**: Christian Berg, Ryszard Szwarc
- **Copyright**: Copyright © 2026 Christian Berg, Ryszard Szwarc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.04690 (`arXiv:2510.04690v2`); DOI: https://doi.org/10.1007/s43036-026-00537-2; *Adv. Oper. Theory* 11, 63 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Faithfulness

This formalization covers all definitions, constructions, equations, intermediate lemmas,
propositions, theorems, corollaries, and remarks of the compiled source
`besz10v2.tex` (`arXiv:2510.04690v2`, published as *Adv. Oper. Theory* 11, 63 (2026)) inside
`namespace Papers.arxiv_2510_04690`, verified strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Non-vacuity of the standing indeterminate Jacobi assumptions is verified constructively by the
explicit witness $a_n = 2^n, b_n = 0$ (`isIndeterminate_twoPow`) in `DensityConcrete.lean`,
`GrowthLimits.lean`, and `HilbertOptimality.lean`.

## Formalization Notes

None. Every compiled statement in `besz10v2.tex` (`arXiv:2510.04690v2`) is formalized faithfully
under standard Lean axioms.

## Module Map

All modules live under `Papers/arxiv_2510_04690/` (exported via `Papers/arxiv_2510_04690.lean`)
in `namespace Papers.arxiv_2510_04690`, built on canonical carriers from `Mathlib`, `TauCeti`,
and `PaperLib`: `Polynomial.monicThreeTerm`, `Polynomial.favard_theorem`,
`JacobiOperator.minimalHalfLineJacobi`, `JacobiOperator.maximalHalfLineJacobi`,
`LinearPMap.deficiencyIndexPlus`, `LinearPMap.realSpectralPVM`, `HilbertBasis`, `Lp`, `lp`:

1. `Polynomials.lean` — `orthoPoly` ($p_n$), `secondKindPoly` ($q_n$), three-term recurrences,
   bridge to Favard's theorem, `jacobiMoments`, `momentSet a b` ($V$), orthonormality in
   $L^2(\mu)$, and infinite support of representing measures.
2. `Approximants.lean` — exact divided difference `polyDivDiff`, integral representation of
   $q_n(z)$, finite Nevanlinna approximants `nevAn`–`nevDn`, Christoffel–Darboux determinant
   formulas (Proposition `thm:An-Dn`), determinant $= 1$, composition laws, and discrete
   variation-of-parameters formulas.
3. `Operators.lean` — closed Jacobi operator `jacobiClosure a b` ($T = \overline{(J, \mathcal{F})}$),
   sequential closure characterization, conjugation invariance $T\overline{c} = \overline{Tc}$,
   adjoint identities $T^* = J_{\max}$ and $T^{**} = T$, `IsDeterminate` / `IsIndeterminate`,
   `polyIsometry`, and proof via Cayley transform and Stone–Weierstrass that essential
   self-adjointness implies determinacy.
4. `Solutions.lean` — rank-$1$ deficiency subspaces, deficiency indices $(1, 1)$ in the
   indeterminate case, discrete Grönwall uniform-on-compacts estimates, canonical $\ell^2$
   eigensolutions `vecP` ($\mathfrak{p}_z$) and `vecQ` ($\mathfrak{q}_z$), holomorphicity, and
   maximal-operator equations `eq:p,q`.
5. `EntireFunctions.lean` — entire functions `entireF` ($F_c$) and `entireG` ($G_c$) (`eq:FGc`),
   partial-sum convergence locally uniformly on $\mathbb{C}$ and in $L^2(\mu)$, Parseval's
   identity `eq:Pars`, and uniqueness on `supp μ`.
6. `Nevanlinna.lean` — two- and one-variable Nevanlinna entire functions `nevA`–`nevD`
   (`eq:A`–`eq:D`) and `nevA1`–`nevD1` (`eq:A-D`), determinant identities `eq:2vardet` and
   `eq:det`, composition laws, $\langle \mathfrak{p}_{u_1}, \mathfrak{p}_{u_2} \rangle$ formula,
   and derivative Wronskian identities.
7. `DomainCriterion.lean` — symplectic boundary form `sympForm`, characterization of $D(T)$
   inside $D(T^*)$, Theorem `thm:pqmain` (i)–(iii) and diagonal non-membership, and concrete
   domain subspaces `subspaceP`, `subspaceQ`, `subspaceM`, `subspaceP_at`, `subspaceQ_at`,
   `subspaceM_at` (`eq:P`–`eq:M`).
8. `Extensions.lean` — boundary seeds `extSeed`, direct-sum domains `extDomain` (`eq:domTt`),
   full classification `saExt` ($T_t$, $t \in \mathbb{R} \cup \{\infty\}$) of all self-adjoint
   extensions of $T$, and nonreal nonvanishing of $B(z) + r D(z)$ and $D(z)$.
9. `SpectralMeasures.lean` — explicit Green-kernel resolvent, Hilbert–Schmidt compact resolvent
   of every self-adjoint extension $S \ge T$, simple discrete eigenbasis, N-extremal spectral
   measures `nExtremalMeasure` ($\mu_t$, `eq:Next`), $\mu_t \in V$, M. Riesz polynomial density
   in $L^2(\mu_t)$, and Nevanlinna's resolvent formula `eq:Npar`.
10. `Indeterminacy.lean` — von Neumann self-adjoint extensions from $(p_n(i)) \in \ell^2$, full
    equivalence `isIndeterminate_iff_not_isEssentiallySelfAdjoint`, and
    `memℓp_orthoPoly_I_iff_isIndeterminate`.
11. `NExtremal.lean` — Proposition `thm:supportNext` (i)–(iii): discrete real zero-set supports
    of $\mu_t$, pure-point Dirac decomposition, disjointness and Rolle interlacing, unique
    parametrization `paramAt`, and determinacy of $\mu_t - \mu_t(\{x_0\}) \delta_{x_0}$.
12. `ExtremalZeroSets.lean` — Stieltjes formula at zero `eq:Npar0`, `muAt` ($\mu[v_0]$, `eq:supp`,
    `eq:N-ext`), `paramBAt`, localization $Z(F)_{v_0} \subseteq \mathbb{R}$, countability of
    $Z(F)_{v_0}$ for $F \in \{A, B, C, D\}$, and infinitude of real zeros of `nevB` and `nevD`.
13. `Density.lean` — Proposition `thm:1-2` (i)–(iii) (complete $L^1$ orthogonality, non-$L^2$
    membership for all $\mu_t \ne \mu_s$ / $\mu_t \ne \mu[v_0]$, and vanishing in $L^2(\mu_s)$
    / $L^2(\mu[v_0])$), Theorem `thm:concrete` (i) and (iii) (density of $P(v_0), P, M(v_0), M$
    in $\ell^2$), Remark `thm:optimal1` for $P(v_0)$, orthonormal basis `hilbertBasisVecP` for
    $\mu[v_0]$, special case $\xi = x_1$ of Lemma `thm:Hilbert`, and orthonormal-basis proof of
    $P(v_0)$ density.
14. `ShiftedJacobi.lean` — shifted sequences `shiftSeq` for $J^{(1)}$, shifted polynomial
    identity $p_n^{(1)} = a_0 q_{n+1}$, `isIndeterminate_shift`, isometric right shift
    `rightShiftOp` with range $\{e_0\}^\perp$, identity $D^{(1)}(u, v) = a_0^2 A(u, v)$,
    transport identity `map_rightShiftOp_subspaceP_at_shift` ($S(P^{(1)}(v_0)) = Q(v_0)$),
    and complete countably-infinite real zero-set characterization
    `zeroSet_complex_countable_infinite_real` for all four functions $A, B, C, D$.
15. `DensityConcrete.lean` — containment $Q(v_0) \le Q \le \{e_0\}^\perp$ (`besz10v2.tex:183`),
    Theorem `thm:concrete` (ii) (`topologicalClosure_subspaceQ_at_eq`,
    `dense_subspaceQ_at_in_orth_e0`, `topologicalClosure_subspaceQ_eq`,
    `dense_subspaceQ_at_sup_e0`, `dense_subspaceQ_sup_e0`), Remark `thm:optimal1` for $Q(v_0)$
    and $Q'(v_0)$ (`subspaceQ'_at`, `not_dense_in_orth_subspaceQ'_at`,
    `not_dense_in_orth_subspaceQ_at_drop`), and non-vacuity witness $a_n = 2^n, b_n = 0$
    (`isIndeterminate_twoPow`).
16. `GrowthLimits.lean` — exact $L^2(\mu)$ norm identities for $D_n(\cdot, v_0)$ and
    $B_n(\cdot, v_0)$, Corollary `thm:limit` ($\lim_{n \to \infty} a_n^2 (p_n(v_0)^2 +
    p_{n+1}(v_0)^2) = \infty$ and $\lim_{n \to \infty} a_n^2 (q_n(v_0)^2 + q_{n+1}(v_0)^2) =
    \infty$), and non-vacuity witness.
17. `HilbertOptimality.lean` — Proposition `thm:ONB` for arbitrary $t \in \mathbb{R} \cup
    \{\infty\}$ (`hilbertBasisVecP_nExtremal`, `hilbertBasisVecP_nExtremal_of_equiv`,
    `exists_seq_hilbertBasisVecP_nExtremal`), Lemma `thm:Hilbert` in full generality (arbitrary
    $\xi \in \mathcal{H}$ with $\langle \xi, x_1 \rangle \ne 0$ and non-density for $n \ge 3$),
    Remark `thm:optimal1` (`eq:P'`, `subspaceP'_at`), Remark `thm:optimal2` (`eq:M'`, `eq:M''`,
    density of `subspaceM'_at` and non-density of `subspaceM''_at`), and non-vacuity witnesses.
