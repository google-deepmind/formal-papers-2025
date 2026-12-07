# Grassmann Cactus Variety and Socle Dimension (`arXiv:2507.21586`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Weronika Buczyńska, Jarosław Buczyński, and Maciej Gałązka**, *Grassmann cactus variety and socle dimension*, [`arXiv:2507.21586`](https://arxiv.org/abs/2507.21586) (dated September 8, 2025; published in *Bulletin of the Polish Academy of Sciences Mathematics* 73 (2025), 11–18, DOI [`10.4064/ba250729-24-8`](https://doi.org/10.4064/ba250729-24-8)).

## Scope

Every formalizable definition, lemma, remark, example (Fun Fact), and theorem in the paper (Sections 1–3) is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms. Section 4 (*Effectiveness*) consists solely of an open conjecture and discussion of open problems and contains no proved statements.

All declarations live inside `namespace Papers.arxiv_2507_21586` and are built directly on canonical scheme-theoretic Grassmannian, Hilbert-scheme, ideal-sheaf, and Artinian-socle carriers.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1: $\mathbb{P} V$, $\operatorname{Gr}(k, V)$, linear span $\langle R \rangle$, socle $\mathfrak{s}$, $\operatorname{socdim} R \le l$, Gorenstein characterization, $\mathfrak{K}^{\circ}_{r,k}(X)$, $\mathfrak{K}_{r,k}(X)$ | [`Papers/arxiv_2507_21586/Defs.lean`](Papers/arxiv_2507_21586/Defs.lean) | `projSpace`, `grassmannianScheme`, `grassmannianZariskiTopology`, `zariskiClosure`, `subGrassmannian`, `linearSpan`, `linearSpan_le_iff`, `localSocle`, `localSocleDim`, `schemeDegree`, `HasSocleDimLE`, `hasSocleDimLE_one_iff_isGorensteinArtin`, `cactusOpen`, `cactusVariety`, `cactusOpenSocle`, `cactusVarietySocle` |
| Section 2, Lemma 2.1 (`lem_subschemes_of_a_finite_local_scheme`), closed immersion $\operatorname{Hilb}_{r-1}(R) \hookrightarrow \mathbb{P}(A)$, and Fun Fact ($\Bbbk[t]/(t^2)$) | [`Papers/arxiv_2507_21586/FiniteLocalHilb.lean`](Papers/arxiv_2507_21586/FiniteLocalHilb.lean) | `hilbLocalToProj`, `isClosedImmersion_hilbLocalToProj`, `hilbRedIsoProjSocle`, `hilbRedIsoProjSymSocle`, `idealDegPredEquivProjSocle`, `DualQuotRing`, `hilbOneDualQuotRingIsoSpec`, `not_isReduced_hilbOneDualQuotRing`, `isEmpty_hilbOneDualQuotRingIsoProjSocle` |
| Section 2, Lemma 2.3 (`lem_subschemes_of_a_finite_scheme`) | [`Papers/arxiv_2507_21586/FiniteSchemeHilb.lean`](Papers/arxiv_2507_21586/FiniteSchemeHilb.lean) | `specPiIsoCoprod`, `hilbFactorι`, `hilbProdIsoCoprod`, `idealDegPredPiEquiv` |
| Section 1 & 3 prerequisites: finite-scheme local stalk decomposition and affine-chart evaluation | [`Papers/arxiv_2507_21586/FiniteSchemeEval.lean`](Papers/arxiv_2507_21586/FiniteSchemeEval.lean) | `finiteSchemeGlobalAlgEquiv`, `schemeDegree_eq_sum_stalks`, `finiteSchemeIsoCoprodStalks`, `exists_nonvanishing_functional_of_finite`, `evalLinearOfChart`, `subschemeOfIdeal`, `vanishingLinearForms_of_quotient_eq_comap` |
| Section 3, Lemma 3.1 (`lem_cactus_of_finite_scheme`), Lemma 3.2 (`lem_cactus_of_finite_scheme_with_large_socle`), Theorem 1.1 (`thm_cactus_and_socle`), $k = 1$ Gorenstein specialization, and Section 1 exact-degree remark | [`Papers/arxiv_2507_21586/GrassmannCactus.lean`](Papers/arxiv_2507_21586/GrassmannCactus.lean) | `hilbProdRedIsoCoprodProjSocle`, `cactus_of_finite_scheme`, `exists_deg_pred_subscheme_of_not_hasSocleDimLE`, `gr_linearSpan_eq_iUnion_deg_pred`, `cactusOpen_eq_cactusOpenSocle`, `cactusVariety_eq_cactusVarietySocle`, `cactusVariety_one_eq_gorenstein`, `cactusOpen_eq_exact_degree_of_card_closedPoints` |
| Intended-domain witnesses ($\Bbbk[x,y]/(x,y)^2 \subset \mathbb{P}(\Bbbk^3)$) and counterexample to the proof slip on line 624 of Lemma 3.2 | [`Papers/arxiv_2507_21586/Examples.lean`](Papers/arxiv_2507_21586/Examples.lean) | `FatPoint2`, `fatPoint2_nonvacuity_witness`, `TruncCubic`, `counterexampleIdeal`, `lemma32_no_subspace_dim_r_sub_one`, `lemma32_exists_subspace_dim_m_sub_one` |

## Formalization Notes

One minor index typo in the proof of Lemma 3.2 (`dim F = r - 1` written instead of `dim F = m - 1`) is documented with a compiling Lean counterexample and repaired proof in [Formalization Notes](#formalization-notes). All theorem and lemma statements of the paper hold as stated.

All formalizable theorem, lemma, and example statements in Weronika Buczyńska, Jarosław Buczyński, and Maciej Gałązka, *Grassmann cactus variety and socle dimension*, `arXiv:2507.21586` (dated September 8, 2025; *Bulletin of the Polish Academy of Sciences Mathematics* 73 (2025), 11–18, DOI `10.4064/ba250729-24-8`), hold as stated. Below is one minor typographical slip inside the proof of Lemma 3.2.

### 1. Index typo in the proof of Lemma 3.2 (`dim F = r - 1` vs `dim F = m - 1`)

- **Source location**: `grassmann_cactus_and_socle.tex`, lines 622–624 (final paragraph of the proof of Lemma 3.2, `arXiv:2507.21586`, dated September 8, 2025).
- **Discrepancy**: Earlier in the proof (lines 607–618), the authors set $m = \dim\langle R \rangle$ and establish that every $(m - 1)$-dimensional linear subspace $F \subset \langle R \rangle$ containing $\langle Q \rangle$ arises as the linear span $\langle R' \rangle$ of a degree-$(r - 1)$ subscheme $Q \subset R' \subsetneq R$. In the concluding paragraph, the text writes:
  > Define $F' = E + \langle Q \rangle$ and note that $\dim F' \leqslant k + \deg Q \leqslant r - 1$ since $l > k$.
  > Let $F \subset \langle R \rangle$ be any linear subspace such that $F' \subset F$ and $\dim F = r - 1$.

  When $m = \dim\langle R \rangle < r$, no linear subspace $F \subset \langle R \rangle$ can have dimension $r - 1$ whenever $m < r - 1$ (and for $m = r - 1$ such a subspace would equal $\langle R \rangle$ rather than a hyperplane of dimension $m - 1$).
- **Intended repair**: Replace $\deg Q$ and $r - 1$ by $\dim\langle Q \rangle = m - l$ and $m - 1$: in the final case of the proof, the surjective dimension count on lines 615–617 yields $\dim\langle Q \rangle = m - l$, so
  $$\dim F' = \dim(E + \langle Q \rangle) \leqslant k + (m - l) \leqslant m - 1$$
  since $l \geqslant k + 1$. Extending $F'$ inside $\langle R \rangle$ therefore produces a hyperplane $F \subset \langle R \rangle$ with $\langle Q \rangle \subset F' \subset F$ and $\dim F = m - 1$, to which the preceding surjectivity statement directly applies.
- **Lean counterexample**: In [`Examples.lean`](Papers/arxiv_2507_21586/Examples.lean), over any field $\Bbbk$ of arbitrary characteristic, consider the degree-$6$ finite closed subscheme
  $$R = \operatorname{Spec}\bigl(\Bbbk[x, y]/(x, y)^2 \times \Bbbk[t]/(t^3)\bigr) \hookrightarrow \mathbb{P}(\Bbbk^4)$$
  defined by the affine-chart surjection sending $(X_1, X_2, X_3) \mapsto ((x, 0), (y, 0), (0, 1 + t))$ (`counterexampleIdeal`). This subscheme satisfies every standing assumption and places $R$ in the exact final case of Lemma 3.2 for $k = 1$:
  - `counterexample_degree`: $r = \deg R = 6$;
  - `counterexample_not_hasSocleDimLE_one`: $l = \operatorname{socdim} R = 2 > 1 = k$;
  - `counterexample_linearSpan_finrank`: $m = \dim\langle R \rangle = 4 < 5 = r - 1$;
  - `counterexample_quotient_linearSpan_finrank`: $Q \subset R$ has $\dim\langle Q \rangle = 2 = m - l$.
  - `lemma32_no_subspace_dim_r_sub_one` proves $\neg\,\exists F \le \langle R \rangle,\ \dim F = r - 1$, while `lemma32_exists_subspace_dim_m_sub_one` exhibits the intended hyperplane $F \le \langle R \rangle$ with $E + \langle Q \rangle \le F$ and $\dim F = m - 1 = 3$.
- **Repaired theorem**: Lemma 3.2 itself holds unconditionally as stated and is proved via the repaired dimension bound $\dim F = m - 1$ in `exists_deg_pred_subscheme_of_not_hasSocleDimLE` and `gr_linearSpan_eq_iUnion_deg_pred` ([`GrassmannCactus.lean`](Papers/arxiv_2507_21586/GrassmannCactus.lean)).

## Source & Attribution

- **Title**: *Grassmann cactus variety and socle dimension*
- **Authors**: Weronika Buczyńska, Jarosław Buczyński, Maciej Gałązka
- **Source**: [`arXiv:2507.21586v2`](https://arxiv.org/abs/2507.21586) (version dated September 8, 2025; *Bulletin of the Polish Academy of Sciences Mathematics* 73 (2025), 11–18, DOI [`10.4064/ba250729-24-8`](https://doi.org/10.4064/ba250729-24-8))
- **Copyright & License**: Original paper copyright (c) 2025 the author(s), distributed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties as set forth in the license legal code.
- **Adaptation & Non-Endorsement**: This directory contains an AI-generated Lean 4 formalization adapting the mathematical statements and proofs of the source paper. No endorsement by the original authors is implied.
