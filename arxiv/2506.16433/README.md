# Coinductive Well-Foundedness (`arXiv:2506.16433v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Iosif Petrakis, *Coinductive well-foundedness* (`arXiv:2506.16433v2`).
Every compiled definition, example, remark, proposition, theorem, and corollary in
`Constructive_LNP2.tex` (Sections 2–6) is formalized inside
`namespace Papers.arxiv_2506_16433` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or conditional conjecture hypotheses.

## Formalization Notes

The notes below record three statement discrepancies encountered while formalizing the compiled source
`Constructive_LNP2.tex` of Iosif Petrakis, *Coinductive
well-foundedness* (`arXiv:2506.16433v2`), together with their Lean 4 counterexamples on canonical
carriers inside `namespace Papers.arxiv_2506_16433` and the corresponding adjusted formulations proved
under standard Lean axioms.

---

### 1. Typographical Inequality Formula for Binary Products (`\label{prp: basic2}`(iii))

- **Source location**: Proposition 6.4(iii) (`\label{prp: basic2}`,
  `Constructive_LNP2.tex:1694-1697`).
- **Source statement**: For $\mathcal{X} := (X, =_X, <_X)$ and $\mathcal{Y} := (Y, =_Y, <_Y)$ in
  $\exists\text{-}\mathbf{WFSet}$, the inequality on the binary product $\mathcal{X} \times
  \mathcal{Y}$ is displayed at line 1695 as
  $$(x, y) \neq_{X \times Y} (x', y') :\Longleftrightarrow x \neq_X x' \vee y <_Y y',$$
  and the paragraph following the proof (`Constructive_LNP2.tex:1735-1736`) states that
  $\mathrm{pr}_X \colon X \times Y \to X$ and $\mathrm{pr}_Y \colon X \times Y \to Y$ belong to
  $\mathbf{StrExtFunRel}$ and make $\mathcal{X} \times \mathcal{Y}$ a product in
  $(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})$.
- **Discrepancy and Lean counterexample**: In Definition 2.4 (`\label{def: sets}`,
  `Constructive_LNP2.tex:1281`), every inequality relation in $\mathbf{SetIneq}$ (and hence in
  $\mathbf{SetExtIneqRel}$) is required to be symmetric (`(Ineq₂)`). With $y <_Y y'$ in place of
  $y \neq_Y y'$ (`rawProdNe` in `Papers/arxiv_2506_16433/ExistsWellFoundedSets.lean`), on the
  canonical $\exists$-well-founded set $\mathcal{N}:= (\mathbb{N}, =_{\mathbb{N}}, \neq_{\mathbb{N}},
  <_{\mathbb{N}})$ (`SetExtIneqRel.nat`, which is inhabited, strong, dichotomous, discrete, and in
  $\exists\mathbf{WFSet}$):
  - `rawProdNe` holds on $((0, 0), (0, 1))$ because $0 < 1$, yet fails on $((0, 1), (0, 0))$
    because $0 = 0$ and $\neg(1 < 0)$, giving a counterexample to symmetry (`rawProdNe_not_symm_nat`);
  - the second projection $\mathrm{pr}_Y$ fails strong extensionality at $p = (0, 1)$ and
    $q = (0, 0)$ (`rawProdNe_snd_not_strongExt_nat`).
- **Formalization**: `SetExtIneqRel.prod` (`Papers/arxiv_2506_16433/ExistsWellFoundedSets.lean`)
  uses the standard product inequality
  $$(x, y) \neq_{X \times Y} (x', y') :\Longleftrightarrow x \neq_X x' \vee y \neq_Y y'.$$
  With this definition, both projections belong to $\mathbf{StrExtFunRel}$ (`SetExtIneqRel.prodFst`,
  `SetExtIneqRel.prodSnd`), all conclusions of Proposition 6.4(iii) hold
  (`SetExtIneqRel.prod_isExistsWF_left`, `SetExtIneqRel.prod_isExistsWF_right`, `ExistsWFSet.prod`,
  `SetExtIneqRel.prod_isStrong_left`, `SetExtIneqRel.prod_isStrong_right`), and
  $\mathcal{X} \times \mathcal{Y}$ is a categorical binary product in both
  $(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel})$ (`SetExtIneqRel.prodBinaryFanIsLimit`) and
  $(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})$ (`ExistsWFSet.prodBinaryFanIsLimit`).

---

### 2. Binary Coproduct Universal Property vs. Ordinal-Sum Order (`Constructive_LNP2.tex:1736-1737`)

- **Source location**: Remark following Proposition 6.4 (`Constructive_LNP2.tex:1736-1737`),
  referring to $\mathcal{X} + \mathcal{Y}$ from Proposition 6.4(iv) (`\label{prp: basic2}`,
  `Constructive_LNP2.tex:1699-1704`).
- **Source statement**: Line 1703 equips $\mathcal{X} + \mathcal{Y}$ with the ordinal-sum strict
  relation
  $$(i, z) <_{X + Y} (j, u) :\Longleftrightarrow
    i <_{\mathbb{2}} j \vee (i =_{\mathbb{2}} j =_{\mathbb{2}} 0 \mathrel{\&} z <_X u)
    \vee (i =_{\mathbb{2}} j =_{\mathbb{2}} 1 \mathrel{\&} z <_Y u),$$
  and lines 1736-1737 state that the canonical injections $\mathrm{inj}_X \colon X \to X + Y$ and
  $\mathrm{inj}_Y \colon Y \to X + Y$ belong to $\mathbf{StrExtFunRel}$ and make
  $\mathcal{X} + \mathcal{Y}$ a coproduct of $\mathcal{X}$ and $\mathcal{Y}$ in
  $(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})$.
- **Discrepancy and Lean counterexample**: Because $0 <_{\mathbb{2}} 1$, the ordinal sum places
  every left-summand element strictly below every right-summand element: $(0, x) <_{X + Y} (1, y)$
  for all $x \in X$ and $y \in Y$. Taking $\mathcal{X} = \mathcal{Y} = \mathcal{N}$
  (`ExistsWFSet.nat`), any relation-preserving map $f \colon \mathcal{N} + \mathcal{N} \to
  \mathcal{N}$ in $\mathbf{StrExtFunRel}$ must satisfy $n \le f(0, n) < f(1, 0)$ for every
  $n \in \mathbb{N}$, which is impossible at $n = f(1, 0)$. In
  `Papers/arxiv_2506_16433/SumAndLexWellFounded.lean`:
  - `isEmpty_strExtFunRel_nat_sum_nat` proves that
    `StrExtFunRel (SetExtIneqRel.nat.sum SetExtIneqRel.nat) SetExtIneqRel.nat` is empty;
  - `not_exists_strExtFunRel_sum_desc_id_nat` and `not_exists_sum_desc_id_nat` show directly that
    the identity morphisms $(\mathrm{id}_{\mathcal{N}}, \mathrm{id}_{\mathcal{N}})$ admit no
    mediating morphism $\mathcal{N} + \mathcal{N} \to \mathcal{N}$ (since $(0, 1) <_{\mathcal{N} +
    \mathcal{N}} (1, 0)$ would force $1 <_{\mathbb{N}} 0$);
  - `not_isColimit_sumBinaryCofan_setExtIneqRel_nat` and
    `not_isColimit_sumBinaryCofan_existsWFSet_nat` refute `CategoryTheory.Limits.IsColimit` for the
    ordinal-sum cofan in $(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel})$ and in
    $(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})$.
- **Adjusted formulations**: Proposition 6.4(iv) itself holds verbatim for the ordinal sum
  (`SetExtIneqRel.sum_isExistsWF`, `ExistsWFSet.sum`, `SetExtIneqRel.sum_isStrong`,
  `SetExtIneqRel.sum_isDichotomous`, and `SetExtIneqRel.sumInl` / `SetExtIneqRel.sumInr` in
  `StrExtFunRel`), and both natural categorical coproduct statements are formalized in
  `Papers/arxiv_2506_16433/SumAndLexWellFounded.lean`:
  1. Forgetting the strict relation, the underlying sum `SetExtIneq.sum` is a categorical binary
     coproduct in $(\mathbf{SetExtIneq}, \mathbf{StrExtFun})$
     (`SetExtIneq.sumBinaryCofanIsColimit`).
  2. Equipping $X + Y$ with the summandwise disjoint-union strict relation without cross-summand
     comparisons (`SetExtIneqRel.disjSum` / `ExistsWFSet.disjSum`, which remains in
     $\exists\mathbf{WFSet}$ via `SetExtIneqRel.disjSum_isExistsWF`), `ExistsWFSet.disjSum` is a
     categorical binary coproduct in $(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})$
     (`ExistsWFSet.disjSumBinaryCofanIsColimit`).

---

### 3. Implicit Non-Degeneracy Hypotheses for $\mathrm{pr}_1^{\mathcal{X}} \notin \mathbf{StrExtFunRel}$ (`\label{prp: sigmaset}`(i))

- **Source location**: Proposition 6.7(i) (`\label{prp: sigmaset}`,
  `Constructive_LNP2.tex:1857-1874`, proof at `1902-1904`).
- **Source statement**: For an arbitrary $\mathcal{I}$-family of sets $\mathcal{X}:= (\chi_0,
  \chi_1)$ in $(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel})$, Proposition 6.7(i) states without
  side conditions that the first projection $\mathrm{pr}_1^{\mathcal{X}} \colon \sum_{i \in I}
  \chi_0(i) \leadsto I$ belongs to $\mathbf{StrExtFun}$, *"but not in $\mathbf{StrExtFunRel}$."*
- **Discrepancy and Lean counterexamples**: As the proof at lines 1902-1904 makes explicit, the
  derivation $\mathrm{pr}_1^{\mathcal{X}}(i, x) <_I \mathrm{pr}_1^{\mathcal{X}}(j, y) \Rightarrow
  i <_I i \Rightarrow \bot_{\mathbb{N}}$ uses both (a) irreflexivity of $<_I$ via Proposition 6.3(i)
  (`\label{prp: basic1}`, requiring $\mathcal{I} \in \exists\mathbf{WFSet}$) and (b) the existence
  of some $i \in I$ and $x, y \in \chi_0(i)$ with $x <_{\chi_0(i)} y$. Without those two
  hypotheses, $\mathrm{pr}_1^{\mathcal{X}}$ can preserve the strict relation:
  - Within $\exists\mathbf{WFSet}$ on inhabited, strong, dichotomous, discrete carriers: for
    $\mathcal{I} = \mathcal{N}$ and the constant family with singleton fiber
    `unitNat := SetExtIneqRel.nat.subset {0}` (`unitNat_isExistsWF`, `unitNat_isStrong`,
    `unitNat_isDichotomous`, `unitNat_isDiscrete`, inhabited by `unitNatZero`), no fiber has a
    strict inequality, and $\mathrm{pr}_1^{\mathcal{X}}$ lifts to `constUnitNatPr₁` in
    `StrExtFunRel` (`Papers/arxiv_2506_16433/SigmaWellFoundedSets.lean`).
  - In $(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel})$ outside $\exists\mathbf{WFSet}$: for the
    index object `leNat := (ℕ, =, ≠, ≤)` with nontrivial fiber $\mathcal{N}$ (containing $0 < 1$),
    $i \le i$ holds for every $i \in \mathbb{N}$, and $\mathrm{pr}_1^{\mathcal{X}}$ lifts to
    `constLeNatNatPr₁` in `StrExtFunRel`.
- **Formalization**: `Papers/arxiv_2506_16433/SigmaWellFoundedSets.lean` proves:
  1. the exact characterization `RelFamily.pr₁_preservesLt_iff`: $\mathrm{pr}_1^{\mathcal{X}}$
     preserves $<$ if and only if $\forall i \in I,\, \forall x, y \in \chi_0(i),\, x <_{\chi_0(i)}
     y \Rightarrow i <_I i$;
  2. the minimal-logic refutation `RelFamily.negNat_pr₁_preservesLt_of_isExistsWF` (proved without
     *ex falso quodlibet*, matching lines 1902-1904) and the non-lifting theorem
     `RelFamily.not_exists_strExtFunRel_pr₁_of_isExistsWF` whenever $\mathcal{I} \in
     \exists\mathbf{WFSet}$ and $\exists i \in I,\, \exists x, y \in \chi_0(i),\, x <_{\chi_0(i)}
     y$; and
  3. the concrete instance `RelFamily.const_nat_nat_pr₁_not_preservesLt` for the constant
     $\mathcal{N}$-family over $\mathcal{N}$.

## Source & Attribution

- **Title**: *Coinductive well-foundedness*
- **Author(s)**: Iosif Petrakis
- **Copyright**: Copyright © 2025 Iosif Petrakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16433 (`arXiv:2506.16433v2`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All declarations are exported through `Papers/arxiv_2506_16433.lean` inside
`namespace Papers.arxiv_2506_16433` and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`):

- **Minimal-logic and constructive fidelity**: Weak arithmetic negation is defined explicitly as
  `negNat P := P → botNat` (`botNat := (0 : ℕ) = 1`), and constructive vs. classical principles
  such as `LeastNumberPrinciple` (`\mathrm{LNP}`) and `ExcludedMiddleNat`
  (`\mathrm{PEM}_{\mathbb{N}}`) are defined as explicit `Prop` predicates so Brouwerian
  implications and equivalences (`leastNumberPrinciple_imp_excludedMiddleNat`,
  `leastNumberPrinciple_iff_excludedMiddleNat`,
  `excludedMiddleNat_of_forall_pemSubset_isTotal`,
  `excludedMiddleNat_of_forall_pemSubset_isDownsetLocated`) retain their constructive mathematical
  content. Minimal-logic arguments in the paper (`botNat_imp_zero_eq`, `botNat_imp_ne_self`,
  `botNat_imp_zero_eq_via_mul`, `ComplementedSubsetNat.IsLeastElem.le_of_mem_one`,
  `SetExtIneqRel.IsExistsWF.negNat_lt_self`,
  `SetExtIneqRel.IsExistsWF.isStronglyEmpty_of_hasNoMinimal`,
  `RelFamily.negNat_pr₁_preservesLt_of_isExistsWF`) are proved directly from Peano induction and
  coinductive well-foundedness without *ex falso quodlibet*.
- **Statement discrepancies**: Three minor statement discrepancies in Section 6 of
  `arXiv:2506.16433v2` (the product inequality typo in Proposition 6.4(iii), the ordinal-sum
  coproduct remark following Proposition 6.4, and the implicit non-degeneracy side conditions for
  $\mathrm{pr}_1^{\mathcal{X}} \notin \mathbf{StrExtFunRel}$ in Proposition 6.7(i)) are documented
  with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Sections | Key Formalized Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_16433/BishopSetsAndNat.lean` | Section 2 (`1196–1286`) | `topNat`, `botNat`, `negNat`; $\mathrm{LNP} \Rightarrow \mathrm{PEM}_{\mathbb{N}}$ (`leastNumberPrinciple_imp_excludedMiddleNat`); minimal-logic consequences of $0 = 1$ (`botNat_imp_ne_self`, `botNat_imp_zero_eq`, `negNat_eq_imp_ne`, `negNat_ne_imp_eq`, `botNat_imp_zero_eq_via_mul`); order laws `(I1)`–`(I5)`; categories `BishopSet`, `SetIneq`, `SetExtIneq` and forgetful functors. |
| `Papers/arxiv_2506_16433/CoinductiveNat.lean` | Sections 2.5, 3, 4 (`1287–1496`) | Strong extensionality and `IsStronglyMonotone` on $\mathbb{N} \to \mathbb{N}$; coinductive well-foundedness `ExistsWFNat` ($\exists\mathrm{WF}_{\mathbb{N}}$), constructive Coquand proof `forallWFNat_imp_existsWFNat`, and classical equivalences with `ForallWFNat`, `LeastNumberPrinciple`, and `NoInfiniteDescendingNat`; prime divisibility via $\exists\mathrm{WF}_{\mathbb{N}}$ (`exists_prime_dvd_of_gt_one`); weak/strong complements, `ComplementedSubsetNat`, `pemSubset`, `downset`, and `comap`. |
| `Papers/arxiv_2506_16433/ConstructiveLeastNumber.lean` | Section 5 (`1520–1610`) | Downset locatedness `ComplementedSubsetNat.IsDownsetLocated`; constructive and Brouwerian examples (`IsTotal.isDownsetLocated`, `twoThreeSubset`, `pem_of_pemSubset_isDownsetLocated`); pullback stability `IsDownsetLocated.comap`; least elements `ComplementedSubsetNat.IsLeastElem` and minimal-logic uniqueness/minimality; the constructive least number principle `clnp`, `leastNumberPrinciple_iff_excludedMiddleNat`, and prime divisibility `exists_prime_dvd_via_clnp`. |
| `Papers/arxiv_2506_16433/ExistsWellFoundedSets.lean` | Section 6, Part 1 (`1620–1737`) | Category `SetExtIneqRel` (`IsDichotomous`, `IsStrong`, `StrExtFunRel`); `CoindStep`, `IsExistsWF`, `IsForallWF`, `IsForallOrWF`, and full subcategory `ExistsWFSet`; minimal-logic irreflexivity and strong emptiness of subsets without minimal elements and descending sequence ranges; pullback along `StrExtFunRel`, subsets, Boolean object `ExistsWFSet.bool2`, binary products `ExistsWFSet.prod` + `prodBinaryFanIsLimit` (`\label{prp: basic2}`(i)–(iii)), and `rawProdNe` counterexamples. |
| `Papers/arxiv_2506_16433/SumAndLexWellFounded.lean` | Section 6, Part 2 (`1698–1783`) | Ordinal sum `SetExtIneqRel.sum` and `ExistsWFSet.sum` (`\label{prp: basic2}`(iv)); coproduct counterexamples (`not_isColimit_sumBinaryCofan_existsWFSet_nat`) and categorical coproduct proofs for `SetExtIneq.sum` (`sumBinaryCofanIsColimit`) and `ExistsWFSet.disjSum` (`disjSumBinaryCofanIsColimit`); lexicographic product `SetExtIneqRel.lexProd` and `ExistsWFSet.lexProd` with strongness, dichotomy, and projection benchmarks. |
| `Papers/arxiv_2506_16433/SigmaWellFoundedSets.lean` | Section 6, Part 3 (`1785–1925`) | Indexed families `RelFamily` over `SetExtIneqRel` with transport coherences, `fiberIso`, `const`, and `two`; Sigma-set `RelFamily.sigma`, first projection `RelFamily.pr₁` with exact $<$-preservation criterion `pr₁_preservesLt_iff`, minimal-logic refutation `negNat_pr₁_preservesLt_of_isExistsWF`, and counterexamples `constUnitNatPr₁` / `constLeNatNatPr₁`; closure under strongness, dichotomy, and $\exists$-well-foundedness (`RelFamily.sigma_isExistsWF`, `ExistsWFSet.sigma`); canonical isomorphism `RelFamily.twoSigmaIsoSum` / `ExistsWFSet.twoSigmaIsoSum` ($\sum_{i \in \mathbb{2}} \mathcal{X}_i \cong \mathcal{X} + \mathcal{Y}$). |
| `Papers/arxiv_2506_16433.lean` | Umbrella | Re-exports all six modules formalizing `arXiv:2506.16433v2`. |
