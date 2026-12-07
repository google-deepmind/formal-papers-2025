# Formalization of `arXiv:2505.01936v4`: Algebraic structures arising from the finite condensation on linear orders

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Algebraic structures arising from the finite condensation on linear orders*
- **Author(s)**: Jennifer Brown, Ricardo Suárez
- **Copyright**: Copyright © 2026 Jennifer Brown, Ricardo Suárez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.01936 (`arXiv:2505.01936v4`); DOI: https://doi.org/10.1007/s11083-026-09738-z; *Order* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source manuscript `linearOrders_arxiv_Sept25.tex`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of all compiled definitions, lemmas, propositions, theorems, and corollaries in Sections 1–6 of Brown and Suárez (`arXiv:2505.01936v4`), built entirely in `namespace Papers.arxiv_2505_01936` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Canonical carriers reused: `Mathlib.Order.Types.Arithmetic` (`OrderType`, `OrderType.type`, `OrderType.ToType`, `OrderType.omega0`, `OrderType.lift`), `LinOrd`, `Ordinal` Cantor normal form (`Ordinal.cnfEval`, `Ordinal.cnfCoeff`), `PaperLib.Order.Hom.SigmaLex`, `PaperLib.Order.Hom.SumLex`, `PaperLib.Order.LocallyFiniteBlock.Classification`, `PaperLib.GroupTheory.Semigroup.Regular` (`Semigroup.IsLeftRegularBand`), and `PaperLib.SetTheory.Ordinal.CantorNormalForm`.
- Axioms: every theorem is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero conjectural hypotheses.
- Non-claim boundaries: Section 7 (*Future work*, lines 1004–1010) lists three open research questions rather than mathematical theorems; those open questions are not asserted as axioms or claims.
- Errata: five statements in `arXiv:2505.01936v4` fail under their literal hypotheses and are accompanied by explicit Lean counterexamples and sharp repaired theorems; see [Formalization Notes](#formalization-notes).

## Module Map

Root umbrella: [`Papers/arxiv_2505_01936.lean`](Papers/arxiv_2505_01936/)

| Module | Paper Sections | Formalized Content |
| :--- | :--- | :--- |
| [`OrderType.lean`](Papers/arxiv_2505_01936/OrderType.lean) | §2 (`L140–188`) | Linear orders, well-orders, embeddings (`OrderEmbeds`), disjoint sums (`explicitSumLinearOrder`), lexicographic multiplication `orderTypeLexMul`, indexed sums `orderTypeSigmaLex`, universe lifts, and ordinal embedding `ordToOrderType`. |
| [`Condensation.lean`](Papers/arxiv_2505_01936/Condensation.lean) | §1–2, §4–5 (`L155–168`, `L358–364`, `L574–580`) | General condensations `IsCondensation`, quotient order `CondensationQuot`, finite condensation `finiteCondensationSetoid` / `FiniteCondensationQuot`, classification of `L / ~_F ≅ 1` (`1`, finite, `ω`, `ω*`, `ζ`), well-order inheritance, and sum-distribution criteria + `ω* + ω` counterexample. |
| [`VeryDiscrete.lean`](Papers/arxiv_2505_01936/VeryDiscrete.lean) | §3 (`L208–223`) | Scattered orders `IsScattered`, basis indices `IsBasisIndex`, the `VD_α` (`α < ω₁`) transfinite hierarchy (`IsVeryDiscreteAt`, `IsVeryDiscrete`), order-embedding/countable closure, and the backward direction of Hausdorff's theorem. |
| [`LeftRegularBand.lean`](Papers/arxiv_2505_01936/LeftRegularBand.lean) | §3 (`L227–336`) | `orderTypeCondense`, finite condensation multiplication `orderTypeTimesF`, right absorption, 16-entry multiplication table and associativity on `R = {1, ω, ω*, ζ}` (`BasisR`), `Semigroup.IsLeftRegularBand BasisR`, Hasse diagram of `(R, ≤_{·_F})`, and ordinal subband `BasisRON = {1, ω}`. |
| [`Hausdorff.lean`](Papers/arxiv_2505_01936/Hausdorff.lean) | §3 (`L208–223`) | Transfinite iterated finite condensations `iterCondensationSetoid`, `VD_α` membership of iterated classes, stabilization below `ω₁`, and both directions of Hausdorff's theorem (`hausdorff_scattered_iff_veryDiscrete`, `orderTypeIsScattered_iff_orderTypeIsVeryDiscrete`). |
| [`OrdinalEndomorphisms.lean`](Papers/arxiv_2505_01936/OrdinalEndomorphisms.lean) | §2, §4 (`L194–204`, `L338–441`) | Lexicographic multiplication `lexMul` and monotonicity (`Erratum 1`), ordinal maps `condenseOrd`, `timesFOrd`, `phiLeft`, `phiRight` on `BasisRON`, four-case composition behavior, and agreement between `phiLeft oneRON` iterates and iterated finite condensation quotients. |
| [`FiniteDegreeOrdinals.lean`](Papers/arxiv_2505_01936/FiniteDegreeOrdinals.lean) | §5 (`L443–631`) | Descending-list Cantor normal forms (`IsValidCNFList`, `cnfListOfOrdinal`), ordinal degree (`ordDeg`, `finOrdDeg`, `HasFiniteDeg`), `ω`-power absorption, `phiLeft omegaRON` formula (`ω^{deg α}`), condensation distribution over sums, and `phiLeft oneRON` on finite-degree ordinals. |
| [`DerivedSet.lean`](Papers/arxiv_2505_01936/DerivedSet.lean) | §5 (`L633–638`) | Order-topology derived sets `X^d`, universal identity `1 + derivedSetOrd α = condenseOrd α` for `0 < α`, counterexamples for `0 < α < ω ^ 2` (`Erratum 3`), and sharp equivalence `X^d ≃o (phiLeft oneRON α).ToType ↔ α = 0 ∨ ω ^ 2 ≤ α`. |
| [`FiniteDegreeCNF.lean`](Papers/arxiv_2505_01936/FiniteDegreeCNF.lean) | §6 (`L639–713`) | Formal polynomials `FiniteDegCNF` (`ℕ →₀ ℕ`), `phiEquiv : FiniteDegOrd ≃ FiniteDegCNF`, sequence encoding `cnfToSeq`, formal derivative `bsd`, induced map `bsdDagger`, conjugation `adPhi`, quasi-linearity on single CNFs, antiderivatives `bsi`, and repaired limit-CNF bijection `bsdLimitEquiv` (`Erratum 4`). |
| [`DerivativeLinearity.lean`](Papers/arxiv_2505_01936/DerivativeLinearity.lean) | §6 (`L715–1002`) | CNF normalization operations (`cnfAdd`, `cnfSMul`, `cnfRightMul`, `cnfListAdd`), scalar multiplication formulas, scalar derivative formulas, exact 9-case distribution criterion for `bsd (α + β)`, finite sums of limits, linearity on limit ordinals of finite degree `≥ 2`, general quasi-linearity (`Erratum 5`), and right scalar invariance of `bsd`. |

## Formalization Notes

Source: Jennifer Brown and Ricardo Suárez, *Algebraic structures arising from the finite condensation on linear orders*, [`arXiv:2505.01936v4`](https://arxiv.org/abs/2505.01936) (`linearOrders_arxiv_Sept25.tex`).

This section records compiled statements or displayed mathematical formulas in `arXiv:2505.01936v4` that require adjustment under the paper's standing assumptions, together with compiling Lean 4 counterexamples and sharp repairs. All counterexamples and repairs are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Missing positivity hypothesis in strict left monotonicity of lexicographic multiplication

- **Location**: Section 2, Lemma 2.6, item (3) (line 199 of `linearOrders_arxiv_Sept25.tex`).
- **Compiled claim**: For arbitrary ordinals $\alpha, \beta, \gamma$, if $\beta < \gamma$, then $\beta \alpha < \gamma \alpha$ (where product denotes lexicographic multiplication). While items (1), (2), and (4) of the lemma hold without restricting $\alpha$, item (3) fails when $\alpha = 0$, since $\beta \cdot 0 = 0 = \gamma \cdot 0$.
- **Lean counterexample**: `Papers.arxiv_2505_01936.not_lexMul_lt_lexMul_left_unconditional` in [`OrdinalEndomorphisms.lean`](Papers/arxiv_2505_01936/OrdinalEndomorphisms.lean) (explicitly at $\alpha = 0$, $\beta = 0$, $\gamma = 1$).
- **Sharp repair**: Requiring $0 < \alpha$ restores strict left monotonicity; proved in `Papers.arxiv_2505_01936.lexMul_lt_lexMul_of_pos_right`.

### 2. Typographical right-endpoint index in weak monotonicity of finite condensation

- **Location**: Section 4, Lemma 4.3 (line 367 of `linearOrders_arxiv_Sept25.tex`).
- **Compiled claim**: If $\alpha$ and $\beta$ are ordinals with $\alpha < \beta$, then the final equality in the display literally writes
  $$\phi^F_l(1)(\alpha) = \phi^F_r(1)(\alpha) \leq \phi^F_r(1)(\beta) = \phi^F_l(1)(\alpha),$$
  equating $\phi^F_r(1)(\beta)$ with $\phi^F_l(1)(\alpha)$ rather than $\phi^F_l(1)(\beta)$.
- **Lean counterexample**: `Papers.arxiv_2505_01936.erratum_phiLeft_oneRON_literal_rhs` in [`OrdinalEndomorphisms.lean`](Papers/arxiv_2505_01936/OrdinalEndomorphisms.lean), witnessing $\alpha = 0 < 1 = \beta$ where $\phi^F_r(1)(1) = 1 \neq 0 = \phi^F_l(1)(0)$.
- **Sharp repair**: Replacing the trailing $\alpha$ with $\beta$ yields $\phi^F_l(1)(\alpha) = \phi^F_r(1)(\alpha) \leq \phi^F_r(1)(\beta) = \phi^F_l(1)(\beta)$, proved in `Papers.arxiv_2505_01936.phi_oneRON_lt_mono`.

### 3. Order-topology derived set versus finite condensation for positive finite-degree ordinals below $\omega^2$

- **Location**: Section 5, line 635 of `linearOrders_arxiv_Sept25.tex`.
- **Compiled claim**: States that if $X = \alpha$ is an ordinal of finite degree equipped with the order topology, then its topological derived set $X^{\mathrm{d}}$ with the inherited order is order-isomorphic to $\phi^F_l(1)(\alpha) \cong \boldsymbol{c}_F(\alpha)$.
- **Reason it fails**: Under the order topology on $\alpha$, the first infinite limit point is $\omega$ (which contributes an element to $X^{\mathrm{d}}$), whereas the initial finite block $[0, \omega)$ is collapsed into a single initial point in $\alpha / {\sim_F}$. Consequently, for every positive ordinal $\alpha$, the exact ordinal identity is
  $$1 + \operatorname{o.t.}(X^{\mathrm{d}}) = \operatorname{o.t.}(\alpha / {\sim_F}).$$
  Whenever $0 < \alpha < \omega^2$ (finite degree $0$ or $1$), $\operatorname{o.t.}(X^{\mathrm{d}}) < \omega$, so adding $1$ on the left strictly increments the finite ordinal and $\operatorname{o.t.}(X^{\mathrm{d}}) + 1 = \phi^F_l(1)(\alpha) \neq \operatorname{o.t.}(X^{\mathrm{d}})$. In particular, for $\alpha = 1$ (degree $0$) and for the limit ordinal $\alpha = \omega$ (degree $1$), $X^{\mathrm{d}} = \emptyset$ has order type $0$ while $\phi^F_l(1)(\alpha) = 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2505_01936.erratum_derivedSet_one_ne_condenseOrd` ($\alpha = 1$),
  - `Papers.arxiv_2505_01936.erratum_derivedSet_omega0_ne_condenseOrd` ($\alpha = \omega$),
  - `Papers.arxiv_2505_01936.erratum_derivedSet_finiteDeg_counterexample`, and
  - `Papers.arxiv_2505_01936.not_nonempty_orderIso_derivedSet_of_lt_omega0_sq` (every space $X \simeqo \alpha$ with $0 < \alpha < \omega^2$) in [`DerivedSet.lean`](Papers/arxiv_2505_01936/DerivedSet.lean).
- **Sharp repair**:
  - Universal identity $1 + \operatorname{o.t.}(\alpha^{\mathrm{d}}) = \phi^F_l(1)(\alpha)$ for all $0 < \alpha$: `Papers.arxiv_2505_01936.derivedSetOrd_eq_of_pos`.
  - Complete characterization: $X^{\mathrm{d}} \simeqo (\phi^F_l(1)(\alpha))$ holds if and only if $\alpha = 0$ or $\omega^2 \leq \alpha$ (`Papers.arxiv_2505_01936.nonempty_orderIso_derivedSet_phiLeft_iff_eq_zero_or_sq_le`), equivalently for finite-degree ordinals if and only if $\alpha = 0$ or $\deg(\alpha) \geq 2$ (`Papers.arxiv_2505_01936.nonempty_orderIso_derivedSet_of_hasFiniteDeg_iff` and `nonempty_orderIso_derivedSet_of_finOrdDeg_ge_two`).

### 4. Non-closure of limit CNFs under $\partial_F$ and $\partial_F^\star(\partial_F(\alpha))$ inverse failure

- **Location**: Section 6, Corollary 6.3 (lines 684–688 of `linearOrders_arxiv_Sept25.tex`).
- **Compiled claim**: States that when restricted to the set of limit ordinals of finite degree, $\partial_F^\star$ defines a function and is the inverse of $\partial_F$.
- **Reason it fails**: By Proposition 6.2 (lines 668–676), $\partial_F^\star(\beta)$ is indeed a singleton whenever $\beta$ has constant term $0$. However:
  1. $\partial_F$ does not preserve limit ordinals (as later remarked at line 973): whenever $\alpha$ has a nonzero $\omega$-coefficient ($a_1 > 0$), $\partial_F(\alpha)$ has nonzero constant term $a_1$, so $\partial_F(\alpha)$ is a successor ordinal. For example, $\partial_F(\omega^2 + \omega) = \omega + 1$.
  2. Consequently, $\partial_F^\star(\partial_F(\alpha))$ is infinite rather than $\{\alpha\}$ whenever $a_1 > 0$: for $\alpha = \omega^2 + \omega$, $\partial_F^\star(\partial_F(\omega^2 + \omega))$ contains $\omega^2 + \omega$ as well as $\omega^2 + j$ for every natural number $j \geq 1$.
  3. Moreover, the canonical singleton branch on limit CNFs ($\partial_{F,\mathrm{lim}}^\star(\beta)$, shifting every exponent up by $1$) fails to surject onto positive limit CNFs: for every $g$, $\partial_{F,\mathrm{lim}}^\star(g)$ has $\omega$-coefficient $a_1 = g(0) = 0$, so positive limit CNFs with $a_1 \neq 0$ (such as $\omega$) lie outside its image.
- **Lean counterexamples**:
  - `Papers.arxiv_2505_01936.erratum_bsd_not_closed_on_limits` ($\omega^2 + \omega \mapsto \omega + 1$),
  - `Papers.arxiv_2505_01936.erratum_bsi_bsd_not_singleton_on_limit` ($\partial_F^\star(\partial_F(\omega^2 + \omega))$ is infinite), and
  - `Papers.arxiv_2505_01936.bsiLimit_not_surjective_on_isLimitCNF` ($\omega$ is omitted from the image of the canonical singleton shift) in [`FiniteDegreeCNF.lean`](Papers/arxiv_2505_01936/FiniteDegreeCNF.lean).
- **Sharp repair**: Restricting $\partial_F$ to limit CNFs $\{f \mid f(0) = 0\}$ yields an injection into all finite-degree CNFs (`bsd_injOn_isLimitCNF`), and in fact an equivalence `bsdLimitEquiv : {f : FiniteDegCNF // IsLimitCNF f} ≃ FiniteDegCNF` whose inverse is the canonical shift `bsiLimit` (`bsd_bsiLimit`, `bsiLimit_bsd_of_isLimitCNF`); furthermore, on any limit CNF $f$, $\partial_F^\star(\partial_F(f)) = \{f\}$ holds if and only if $f(1) = 0$ (`bsi_bsd_eq_self_singleton_iff`, `bsi_bsd_infinite_iff`).

### 5. Coefficient degree typo in the general quasi-linearity exponent

- **Location**: Section 6, Theorem 6.10, displays (lines 957 and 961) and proof display (line 968) of `linearOrders_arxiv_Sept25.tex`.
- **Compiled claim**: Writes
  $$\partial_F\left(\sum_{i=1}^s p_i \alpha_i\right) \cong \sum_{i=1}^s \left((p_i - 1) a_{n_i} \omega^{\deg(a_i) - 1} + \partial_F(\alpha_i)\right),$$
  taking $\deg(a_i) - 1$ (degree of the scalar natural-number coefficient $a_i$, which is $0$) instead of $\deg(\alpha_i) - 1$ (equivalently $n_i - 1$).
- **Lean counterexample**: `Papers.arxiv_2505_01936.erratum_lol_literal_deg_coeff` in [`DerivativeLinearity.lean`](Papers/arxiv_2505_01936/DerivativeLinearity.lean), taking $s = 2$, $p_1 = p_2 = 2$, $\alpha_1 = \alpha_2 = \omega^2$, where the LHS equals $4 \omega$ while substituting $\deg(1) - 1 = 0$ in the RHS gives $(1 + \omega) + (1 + \omega) = 2 \omega \neq 4 \omega$.
- **Sharp repair**: Replacing $\deg(a_i) - 1$ with $\deg(\alpha_i) - 1$ makes both displays in Theorem 6.10 hold verbatim; proved in `Papers.arxiv_2505_01936.bsd_linear_comb_list_eq_one`, `bsd_linear_comb_list_eq_two`, `bsd_linear_comb_fin_eq_one`, `bsd_linear_comb_fin_eq_two`, `condenseOrd_linear_comb_fin_eq_one`, and `condenseOrd_linear_comb_fin_eq_two`.
