# A Simple Formalization of Alpha-Equivalence (`arXiv:2507.10181v7`)

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kalmer Apinis and Danel Ahman, *A simple formalization of
alpha-equivalence*, `arXiv:2507.10181v7` (published in *Logical Methods in Computer Science*, Vol. 22,
Issue 4, 2026; DOI `10.46298/lmcs-22(4:15)2026`).

## Source & Attribution

- **Title**: *A simple formalization of alpha-equivalence*
- **Author(s)**: Kalmer Apinis, Danel Ahman
- **Copyright**: Copyright © 2026 Kalmer Apinis, Danel Ahman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10181 (`arXiv:2507.10181v7`); DOI: https://doi.org/10.46298/lmcs-22(4:15)2026; Logical Methods in Computer Science, Volume 22, Issue 4 (November 9, 2026) lmcs:16043
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, inductive relation, property, corollary, decision procedure, refresh algorithm,
de Bruijn comparison, and worked example in the compiled source
(`main.tex` and Appendix A `rocq/LamDirect.v` /
`rocq/LamDBdetour.v`, `arXiv:2507.10181v7`) is formalized and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders.
All declarations live inside `namespace Papers.arxiv_2507_10181`.

## Module Overview

- `Papers/arxiv_2507_10181.lean`: Pure top-level umbrella module re-exporting all eight submodules.
- `Papers/arxiv_2507_10181/Defs.lean` (Sections 2–9 core definitions):
  - `FreshSupply`, `VarSupply`: fresh-variable generator (`fresh`, `fresh_not_mem`) and countable
    enumeration (`var`, `toNat`, `var_inj`, `toNat_var`, `toNat_none`) with scoped instances on
    `ℕ` and `String`, `VarSupply.ofDenumerable` for any `Denumerable` type, and the induced
    `instFreshSupplyOfVarSupply`.
  - `Lam`, `fv`, `vars`, `listDiff`, `height`, `ssubst_height`: untyped $\lambda$-terms, free and
    occurring variable lists, list difference, term height, and height invariance under single
    variable simple substitution.
  - `VarAlpha`, `Alpha`: inductive context-indexed $\alpha$-equivalence for variables and terms.
  - `ssubst`, `Subst`, `subst`: simple substitution, partial 5-constructor relational
    capture-avoiding substitution (`varEq`, `varNeq`, `app`, `absEq`, `absNF`), and well-founded
    capture-avoiding substitution decreasing on `height t`.
  - `decVarAlpha`, `decAlpha`, `BVC`, `vcRefresh`: boolean decision procedures, Barendregt's
    Variable Convention predicate, and well-founded binder refresh decreasing on `height t`.
- `Papers/arxiv_2507_10181/SyntaxAlpha.lean` (Sections 2–4):
  - Worked $\alpha$-equivalence derivations (`alpha_const_second`, `shadow_example`,
    `shadow_example_string`).
  - Equivalence, congruence, and equational-logic context properties: `alphaRefl`, `alphaSym`,
    `alphaTrans`, `alphaFV` (contextual `listDiff (fv t) xs = listDiff (fv u) ys`), `alphaFV'`,
    `alphaConvAppR`, `alphaConvAppL`, `alphaConvAbs`, `alphaRemShadowed` (both `x = x'` and
    `y = y'` branches), `alphaCtxImplGlobs`, `alphaCtxWeaken`, `alphaCtxWeakenLeft`,
    `alphaCtxStrengthen`, and `alphaSwap`.
- `Papers/arxiv_2507_10181/Decision.lean` (Section 8):
  - `varAlphaSpec`, `decAlphaSpec`, scoped `instDecidableAlpha`: soundness and completeness of
    the decision procedure and `Decidable` instance for context-indexed $\alpha$-equivalence, plus
    worked examples `test1` and `test2`.
- `Papers/arxiv_2507_10181/SubstitutionProps.lean` (Sections 5–6):
  - Free-variable invariants, height invariance, equivariance, worked Example 5.1
    (`example_subst_capture` and `example_subst_capture_not_direct`), and 5-constructor relational
    substitution properties (`substFreshVarAlpha` with `y ∉ fv u`, `alphaSubstUnusedVar`
    concluding syntactic equality `t = v`, `substAlphaMain`, `substAlpha`, `substAlphaSimple`,
    `substFunctional`, `contraction`, `substitutivity`, `congruence`).
- `Papers/arxiv_2507_10181/Substitution.lean` (Section 7):
  - Freshness renaming (`alphaSubstFresh'`, `alphaSubstFresh`), relational-to-simple agreement
    (`substIsSimpleSubst`), refreshing invariants (`substRefresh`, `alphaSubstRefresh`,
    `substRefreshSpec`, `substRefreshInvariant`), congruence (`alphaSubstFun`), soundness
    (`subst2SubstFn`), constructive specification witness (`substExists`), and benchmark check
    `subst_string_benchmark`.
- `Papers/arxiv_2507_10181/BVC.lean` (Sections 9–10):
  - Barendregt's Variable Convention (`bvcProp`, `vcEq`, `bvcSsubst`, `ssubstSwap`), correctness
    of `vcRefresh` (`alphaVcRefresh`, `vcRefreshProp`), computational and relational Substitution
    Lemmas (`substComm`, `substSwap`), and the concrete intended-domain witness
    `intendedDomainWitness`.
- `Papers/arxiv_2507_10181/DeBruijn.lean` (Section 11.1 & Section 11.2a):
  - Native de Bruijn syntax (`LamDB`, `AlphaDBNative`, `globals`, `lift`, `substGlobalDB`,
    `substGlobalDB_comp`, `substDBCtx_congr`) and de Bruijn detour translation (`findVar`,
    `lam2DB`, `substDBCtx`, `AlphaDB`, `alphaDBFV`, `alphaDBConvAbs`, `subst_lam2DB_contextual`,
    `alphaDBSubstAlphaMain`, `substDBCtx_swap`, `alphaDBSubstSwapRel`, and corollaries).
- `Papers/arxiv_2507_10181/DeBruijnDetour.lean` (Section 11.2b & direct equivalence):
  - Decision procedure (`eqDB`, `eqDB_spec`, `decAlphaDB`, `decAlphaDBSpec`, `test1_db`,
    `test2_db`), executable substitution and VC properties under `AlphaDB` (`alphaDBVcRefresh`,
    `alphaDBVcEq`, `alphaDBSubstFun`, `alphaDBSubst2SubstFn`, `alphaDBSubstExists`,
    `alphaDBSubstSwap`), and exact correspondence with direct `Alpha` on equal-length and empty
    contexts (`varAlpha_iff_findVar_of_length_eq`, `alpha_iff_alphaDB_of_length_eq`,
    `alpha_iff_alphaDB`, `alphaDB_not_implies_alpha_diff_length`).

## Formalization Notes

None.
