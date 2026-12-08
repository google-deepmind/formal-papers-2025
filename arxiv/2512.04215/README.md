# Formalization of `arXiv:2512.04215v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source of
Marzia Mazzotta, Paola Stefanelli, and Magdalena Wiertel, *Quasi racks, quasi bijective and quasi
non-degenerate set-theoretic solutions of the Yang–Baxter equation* (`arXiv:2512.04215v2`,
`Manuscript.tex`). Each item is paired with a compiling
counterexample and a sharp amended theorem in `Papers/arxiv_2512_04215/`.

---

### 1. Remark 2.2 (lines 560–564) and Proof of Theorem 2.22 (line 1194)

- **Compiled statement**: Remark 2.2 asserts that if $(X, r)$ is a set-theoretic solution of the
  Yang–Baxter equation admitting a commuting relative inverse $r^- : X \times X \to X \times X$,
  then $(X, r^-)$ is automatically a solution of the Yang–Baxter equation (and hence $(X, r)$ is
  quasi bijective). The proof of Theorem 2.22 (line 1194) cites Remark 2.2 to conclude that
  $(X, r_\triangleright^-)$ is a solution once $r_\triangleright^-$ is shown to be a relative
  inverse of $r_\triangleright$.
- **Details**: Remark 2.2 (line 562) asserts that $(ab)^- = b^- a^-$ for arbitrary elements
  $a, b$ admitting commuting relative inverses $a^-, b^-$, and applies this identity to both sides
  of the Yang–Baxter equation. In general, $(ab)^- = b^- a^-$ fails without commutativity of the
  idempotents $a^0 = a a^-$ and $b^0 = b b^-$ with $b$ and $a$ (here, `map12 r0` commuting with
  `map23 r` and `map23 r0` commuting with `map12 r`); in fact, a set-theoretic YBE solution $r$
  with a commuting relative inverse $r^-$ need not have $(X, r^-)$ satisfy the Yang–Baxter
  equation.
- **Counterexample**: On `X = Fin 4`, `QuasiRackExamples.lean` constructs explicit maps
  `rem22Sol` and `rem22RelInv` and proves
  `Papers.arxiv_2512_04215.exists_ybeSolution_hasRelInv_not_isYBESolution_relInv`:
  `IsYBESolution r`, `Function.HasRelInv r`, and `¬ IsYBESolution (Function.relInv r)`.
- **Formalization**:
  - `Papers.arxiv_2512_04215.isYBESolution_of_isRelInv_of_comm_map_idem` (`QuasiRackExamples.lean`)
    proves that $(X, r^-)$ is a YBE solution whenever $(X, r)$ is a YBE solution with commuting
    relative inverse $r^-$ whose idempotent $r^0 = r \circ r^-$ satisfies
    `map12 r0 ∘ map23 r = map23 r ∘ map12 r0` and `map23 r0 ∘ map12 r = map12 r ∘ map23 r0`.
  - The statement of **Theorem 2.22** itself remains completely true without extra hypotheses:
    `QuasiBijectiveDerived.lean` proves `QuasiRack.isYBESolution_derivedMapInv_of_condTripleStar`
    and `QuasiRack.isQuasiBijective_derivedMap_of_condTripleStar` directly by passing to the inverse
    quasi rack `InvQuasiRack X` and conjugating by the coordinate swap `swapConj` (the same
    argument also establishes Example 2.26(2) without invoking Remark 2.2).

---

### 2. Example 2.12 (Cocycle Quasi Rack, lines 696–721)

- **Compiled statement**: Given a rack $(X, \triangleright)$, a finite set $S$, and a family of
  maps $\alpha_{i,j} : S \times S \to S$ satisfying the three cocycle axioms of Example 2.12
  (each $\alpha_{i,j}(s, -)$ admits a commuting relative inverse, the cocycle identity holds, and
  $\alpha_{i, j \triangleright k}(s, -)^0 \circ \alpha_{j, k}(t, -) =
  \alpha_{j, k}(t, -) \circ \alpha_{i, k}(s, -)^0$), Example 2.12 defines a shelf structure on
  $X \times S$ by $(i, s) \triangleright_\alpha (j, t) = (i \triangleright j,\, \alpha_{i,j}(s, t))$
  and asserts that $(X \times S, \triangleright_\alpha)$ is a quasi rack assuming only that $S$ is
  finite (not $X$).
- **Details**: Finiteness of $S$ alone does not ensure that the left translation
  $L_{(i, s)}$ on $X \times S$ admits a commuting relative inverse when $X$ is infinite: if $L_i$
  has infinite orbits on $X$ and $\alpha_{i, k}(s, -)$ changes rank along an orbit, no map
  $g : X \times S \to X \times S$ can satisfy $L_{(i, s)} g L_{(i, s)} = L_{(i, s)}$ and
  $L_{(i, s)} g = g L_{(i, s)}$.
- **Counterexample**: In `QuasiRackExamples.lean`, taking the infinite shift rack `ShiftRackInt`
  on $\mathbb{Z}$ ($i \triangleright j = j + 1$), $S = \mathrm{Fin}\,2$, and
  `shiftCocycle` $\alpha_{i,k}(s, t) = 0$ if $k \le 0$ and $t$ if $k > 0$,
  `isCocycleQuasiRackData_shiftCocycle` verifies all three cocycle axioms of Example 2.12 while
  `not_hasRelInv_leftMul_shiftCocycle` proves that $L_{(0, 0)}$ admits no commuting relative
  inverse.
- **Formalization**: Assuming both $X$ and $S$ are finite alongside the three cocycle axioms
  (`IsCocycleQuasiRackData`), `CocycleShelf.quasiRackOfFinite` (`QuasiRackExamples.lean`) proves
  that $(X \times S, \triangleright_\alpha)$ is a quasi rack.

---

### 3. Remark 3.7 (lines 1873–1876)

- **Compiled statement**: Following Lemma 3.6, Remark 3.7 states that
  the proof of $\lambda_x(y \triangleright z) = \lambda_x(y) \triangleright \lambda_x(z)$ in
  Lemma 3.6 uses only condition `(Y1)` (and not `(Y2)` or `(Y3)`), and hence holds for any pair of
  maps $(\lambda, \rho)$ on $X$ with quasi left non-degenerate $\lambda$ satisfying `(Y1)`.
- **Details**: The proof of Lemma 3.6 (line 1845) uses `(Y2)` to relate $\rho$ to
  $\lambda$. Condition `(Y1)` ($\lambda_x \lambda_y = \lambda_{\lambda_x(y)} \lambda_{\rho_y(x)}$)
  does not constrain $\rho$ sufficiently to make $\lambda_x$ preserve the derived operation
  $y \triangleright z = \lambda_y \rho_{\lambda_z^-(y)}(z)$.
- **Counterexample**: On `Bool`, `DerivedShelfIdentities.lean` constructs explicit $\lambda$ and
  $\rho$ satisfying `IsQuasiLeftRegularY1` (every $\lambda_x$ has a commuting relative inverse,
  $\lambda_x^0$ commutes with $\lambda_y$, and `(Y1)` holds) for which
  `exists_isQuasiLeftRegularY1_not_hom_derivedShelfOp` proves that $\lambda_x$ fails to be a
  homomorphism for `derivedShelfOp`.
- **Formalization**: Adding `(Y2)` (alongside `(Y1)` and the quasi left regular hypotheses of
  `IsQuasiLeftRegularY1`) suffices without `(Y3)`: `ybeLeft_derivedShelfOp_of_y1_y2`
  (`DerivedShelfIdentities.lean`) proves
  $\lambda_x(y \triangleright z) = \lambda_x(y) \triangleright \lambda_x(z)$ under `(Y1)` and `(Y2)`.

---

### 4. Definition 4.2 (lines 2092–2103) and Theorem 4.3 (lines 2119–2129)

- **Compiled statement**: Definition 4.2 defines a generalized twist of a shelf $(X, \triangleright)$
  as a family of shelf endomorphisms $\varphi : X \to \mathrm{End}(X, \triangleright)$ satisfying
  the existence of relative inverses $\varphi_a^-$, compatibility with $\triangleright$ (conditions
  corresponding to `IsGTwistPrecond`), and the twist cocycle identity
  $\varphi_a \varphi_b = \varphi_{\varphi_a(b)} \varphi_{\varphi_{\varphi_a(b)}^-(\varphi_a(b) \triangleright a)}$
  (omitting pairwise idempotent commutativity $\varphi_a^0 \circ \varphi_b = \varphi_b \circ \varphi_a^0$).
  Theorem 4.3 asserts that $r_\varphi(a, b) = (\varphi_a(b),\, \varphi_{\varphi_a(b)}^-(\varphi_a(b) \triangleright a))$
  is a quasi left non-degenerate YBE solution satisfying (A)–(C) if and only if $\varphi$ is a
  generalized twist.
- **Details**: Quasi left non-degeneracy of $r_\varphi$ requires
  $\varphi_a^0 \circ \varphi_b = \varphi_b \circ \varphi_a^0$ for all $a, b \in X$ (Definition 2.3).
  Without assuming this condition in Definition 4.2, a family $\varphi$ can satisfy all stated
  conditions of Definition 4.2 while failing $\varphi_a^0 \circ \varphi_b = \varphi_b \circ \varphi_a^0$,
  so $r_\varphi$ is not quasi left non-degenerate.
- **Counterexample**: On the 2-element trivial shelf `Shelf.Trivial Bool` ($x \triangleright y = y$),
  setting $\varphi_a(b) = a$ satisfies all unamended conditions of Definition 4.2 (`IsGTwistPrecond`,
  endomorphism, and cocycle identity), yet $\varphi_a^0 \circ \varphi_b \neq \varphi_b \circ \varphi_a^0$
  for $a \neq b$; `exists_unamended_gtwist_not_isQuasiLeftNondegenerate` (`GTwists.lean`) proves
  that the resulting map `gTwistMap` is not quasi left non-degenerate.
- **Formalization**: Including pairwise idempotent commutativity
  `∀ a b, Function.relIdem (φ a) ∘ φ b = φ b ∘ Function.relIdem (φ a)` in `IsGTwist`
  (`GTwists.lean`) restores the full equivalence in Theorem 4.3
  (`isQuasiLeftNondegenerate_condABC_gTwistMap_iff` and `exists_gTwist_of_condABC`).

---

### 5. Remark 4.4 (lines 2282–2300)

- **Compiled statement**: Remark 4.4 observes that for a quasi rack $(X, \triangleright)$
  satisfying ($\ast$) and ($\ast\ast$), the left multiplication family $\varphi_x = L_x$ is a
  generalized twist, and asserts that the resulting map $r_L$ is "exactly the derived map"
  $r_\triangleright$ of $(X, \triangleright)$.
- **Details**: Evaluating
  $r_\varphi(x, y) = (\varphi_x(y),\, \varphi_{\varphi_x(y)}^-(\varphi_x(y) \triangleright x))$ at
  $\varphi_x = L_x$ yields $r_L(x, y) = (x \triangleright y,\, L_{x \triangleright y}^0(x))$
  (`QuasiRack.gTwistMap_leftMul_apply`), whereas the derived map is
  $r_\triangleright(x, y) = (L_x^0(y),\, y \triangleright x)$. Even for a finite dihedral quandle
  (where $L_x^0 = \mathrm{id}$), $r_L(x, y) = (x \triangleright y, x)$ differs from
  $r_\triangleright(x, y) = (y, y \triangleright x)$.
- **Counterexample**: On the 3-element dihedral quandle `Quandle.Dihedral 3`,
  `QuasiRack.gTwistMap_leftMul_ne_derivedMap_dihedral3` (`GTwists.lean`) proves that both
  `QuasiRack.CondStar` and `QuasiRack.CondDoubleStar` hold while
  `gTwistMap (Shelf.leftMul) ≠ QuasiRack.derivedMap (Quandle.Dihedral 3)`, and
  `QuasiRack.isGTwist_leftMul` confirms that $x \mapsto L_x$ is indeed a generalized twist.
- **Formalization**: Taking instead the idempotent family $\varphi_x = L_x^0$ yields a generalized
  twist (`QuasiRack.isGTwist_leftMulIdem`) whose twist map equals the derived map
  $r_\triangleright$ identically (`QuasiRack.gTwistMap_leftMulIdem_eq_derivedMap`, `GTwists.lean`).

## Source & Attribution

- **Title**: *Quasi racks, quasi bijective and quasi non-degenerate set-theoretic solutions of the Yang–Baxter equation*
- **Author(s)**: Marzia Mazzotta, Paola Stefanelli, Magdalena Wiertel
- **Copyright**: Copyright © 2026 Marzia Mazzotta, Paola Stefanelli, Magdalena Wiertel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.04215 (`arXiv:2512.04215v2`); DOI: https://doi.org/10.1142/s0219498827501982; *Journal of Algebra and Its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 of the definitions, propositions, lemmas, theorems, corollaries, examples, remarks, and open questions in `arXiv:2512.04215v2` (`Manuscript.tex`). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or megatheorems.

- **Table 1**: The paper reports computer-assisted (GAP) isomorphism-class counts of racks, quasi racks, derived YBE solutions, and quasi racks satisfying ($\ast$), ($\ast\ast$), and ($\ast\ast\ast$) for sizes $n \in \{2, 3, 4\}$. In `QuasiBijectiveDerived.lean`, the $n = 2$ row `(2, 5, 4, 4, 4, 3)` is formally verified together with semantic soundness of the Boolean classifiers against `Rack`, `QuasiRack`, `IsYBESolution`, `CondStar`, `CondDoubleStar`, and `CondTripleStar` (`table1_size2_classifiers_sound`, `table1_size2_counts`); the larger GAP search counts for $n = 3, 4$ are not recomputed in Lean.
- **Płonka sum projection (`Manuscript.tex:2331`)**: Following the standard universal-algebra convention that the component racks $(X_\alpha, \triangleright_\alpha)$ in Definition 5.1 (`Manuscript.tex:2314–2326`) are nonempty, `plonkaSum_proj_surjective` (`PlonkaSums.lean`) explicitly assumes `[∀ α, Nonempty (X α)]` (without which `Shelf.PlonkaSum.proj` cannot hit an index whose fiber is empty).
- **Open questions**: Questions 2.27 and 3.12 are formalized as universe-polymorphic `Prop` definitions (`QuasiNondegenerateImpliesQuasiBijective` and `DerivedShelfQuasiRackQuestion`).
- **Formalization notes**: Five compiled mathematical inaccuracies identified during formalization (in Remark 2.2 / proof of Theorem 2.22, Example 2.12, Remark 3.7, Definition 4.2 / Theorem 4.3, and Remark 4.4) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Shared Library Modules (`PaperLib/`)

Paper-independent algebraic prerequisites added in `PaperLib/`:

- `PaperLib.GroupTheory.Semigroup.RelativeInverse`: commuting relative inverses (`Semigroup.IsRelInv`, `Function.IsRelInv`, `Function.relInv`, `Function.relIdem`) and additive inverse semigroups (`AddSemigroup.AddInverseSemigroup`).
- `PaperLib.Algebra.YangBaxter.WeakBrace`: weak braces and dual weak braces (`YangBaxter.WeakBrace`, `YangBaxter.DualWeakBrace`, `WeakBrace.lambdaFun`, `WeakBrace.rhoFun`, `WeakBrace.toBraidSolution`, and `SkewLeftBraceAsWeakBrace`).
- `Papers.arxiv_2512_04215.Prerequisites.Algebra.YangBaxter.DualWeakBrace`: Clifford semigroups of $\lambda_a$ and $\rho_a$ maps (`DualWeakBrace.LambdaSubsemigroup`, `DualWeakBrace.RhoSubsemigroup`), trivial dual weak braces on Clifford semigroups (`TrivialDualWeakBrace`), and strong semilattices of skew left braces (`StrongSemilatticeSkewBrace`).
- `PaperLib.Algebra.YangBaxter.StrongSemilattice`: Płonka sums of shelves (`Shelf.PlonkaBundle`, `Shelf.PlonkaSum`), the `(Y1)`/`(Y2)`/`(Y3)` characterization of set-theoretic YBE solutions, and strong semilattices of set-theoretic YBE solutions (`StrongSemilatticeSol`).

## Module Map (`Papers/arxiv_2512_04215/`)

All declarations live strictly inside `namespace Papers.arxiv_2512_04215` across the concrete modules in `Papers/arxiv_2512_04215/`:

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | Sections 2–3 core definitions | `IsQuasiBijective`, `IsQuasiLeftNondegenerate`, `IsQuasiRightNondegenerate`, `IsQuasiNondegenerate`, `QuasiRack`, `QuasiQuandle`, `RightShelf`, `RightQuasiRack`, `QuasiRack.derivedMap`, `CondStar`, `CondDoubleStar`, `CondTripleStar`, `derivedShelfOp`, `CondA`, `CondB`, `CondC`, `IsQuasiLeftRegularY1` |
| `WeakBraceSolutions.lean` | Section 1.1 (Thm 1.2, Prop 1.3, Cor 1.4) | `skewLeftBraceOfSubsingletonIdempotents`, `dualWeakBraceOp`, `isQuasiBijective_toBraidSolution`, `isClifford_lambdaSubsemigroup`, `isClifford_rhoSubsemigroup`, `bijOn_range_lambdaFun`, `bijOn_range_rhoFun` |
| `DrinfeldTwists.lean` | Section 1.2 (Def 1.6, Prop 1.7, Thm 1.8, Prop 1.9) | `rackOfBijectiveLeftMul`, `quandleOfBijectiveLeftMul`, `shelfDerivedSol`, `LndDerivedShelf`, `leftDerivedSol`, `twistMap`, `IsTwist`, `isYBESolution_twistMap_iff`, `bijective_iff_bijective_derivedShelfOp`, `isRightNondegenerate_and_bijective_iff_of_finite` |
| `QuasiRackExamples.lean` | Section 2, first half (Rems 2.2, 2.4, 2.9; Lem 2.5; Exs 2.6, 2.7, 2.10, 2.11, 2.12; Lem 2.13) | `exists_ybeSolution_hasRelInv_not_isYBESolution_relInv`, `isYBESolution_of_isRelInv_of_comm_map_idem`, `leftProjSol`, `relInv_unique`, `quasiLyubashenkoSol`, `LeftZeroShelf`, `IdemMapQuasiRack`, `CliffordConjQuasiQuandle`, `CliffordDeformedQuasiRack`, `CliffordCoreQuasiQuandle`, `CocycleShelf.quasiRackOfFinite`, `not_hasRelInv_leftMul_shiftCocycle`, `QuasiRack.leftMulIdem_comp_leftMul_eq` |
| `QuasiRackDerived.lean` | Section 2, middle (Thms 2.15, 2.16; Cors 2.17, 2.21; Rems 2.18, 2.19, 2.20) | `QuasiRack.isYBESolution_derivedMap_of_condStar`, `QuasiRack.isYBESolution_derivedMap_of_condDoubleStar`, `QuasiRack.condDoubleStar_of_condTripleStar`, `not_condTripleStar_deformed_infSemigroup_bool`, `Rem218Two`, `Rem218Three`, `Rem219Four`, `QuasiRack.act_eq_derivedShelfOp_of_condDoubleStar`, `QuasiRack.isYBESolution_and_isLeftNondegenerate_derivedMap_iff` |
| `QuasiBijectiveDerived.lean` | Section 2, second half (Thm 2.22, Lem 2.23, Rem 2.24, Cor 2.25, Ex 2.26, Q 2.27, Table 1 $n = 2$) | `swapConj`, `InvQuasiRack`, `RightInvQuasiRack`, `QuasiRack.derivedMapInv`, `QuasiRack.isQuasiBijective_derivedMap_of_condTripleStar`, `QuasiRack.isQuasiNondegenerate_derivedMap_of_condDoubleStar`, `QuasiQuandle.isQuasiBijective_derivedMap`, `CliffordConjQuasiQuandle.derivedMap_eq_trivialDualWeakBrace`, `CliffordDeformedQuasiRack.isQuasiBijective_derivedMap`, `QuasiNondegenerateImpliesQuasiBijective`, `table1_size2_classifiers_sound`, `table1_size2_counts` |
| `DerivedShelfIdentities.lean` | Section 3, first half (Props 3.1–3.5, Rem 3.4, Lem 3.6, Rem 3.7) | `condA_iff_ybeLeft_eq_of_y1`, `ybeRight_eq_relIdem_of_y1`, `ybeLeft_relIdem_apply_of_y1`, `relInv_ybeLeft_comp_ybeLeft_of_y1`, `ybeRight_relIdem_relInv_of_condABC`, `ybeLeft_derivedShelfOp_of_y1_y2`, `ybeLeft_derivedShelfOp_of_condAB`, `exists_isQuasiLeftRegularY1_not_hom_derivedShelfOp` |
| `DerivedShelves.lean` | Section 3, second half (Thm 3.8, Ex 3.9, Cor 3.10, Ex 3.11, Q 3.12) | `derivedShelfOp_self_distrib`, `DerivedShelf.shelfOfCondABC`, `fin3NotCondBSol`, `constLeftTwistSol`, `instQuasiQuandleDerivedShelfDualWeakBrace`, `exists_nontrivial_non_skew_derivedShelf`, `DerivedShelfQuasiRackQuestion` |
| `GTwists.lean` | Section 4 (Lem 4.1, Def 4.2, Thm 4.3, Rem 4.4) | `relIdemHom`, `relInvHom`, `IsGTwistPrecond`, `IsGTwist`, `gTwistMap`, `exists_unamended_gtwist_not_isQuasiLeftNondegenerate`, `isQuasiLeftNondegenerate_condABC_gTwistMap_iff`, `exists_gTwist_of_condABC`, `QuasiRack.isGTwist_leftMul`, `QuasiRack.gTwistMap_leftMul_ne_derivedMap_dihedral3`, `QuasiRack.gTwistMap_leftMulIdem_eq_derivedMap` |
| `PlonkaSums.lean` | Section 5 (Def 5.1, Thm 5.2, Rem 5.3, Thm 5.4, Ex 5.5, Rem 5.6, Thm 5.7) | `plonkaSum_proj_surjective`, `instQuasiRackPlonkaSum`, `plonkaSum_condTripleStar`, `plonkaSum_condStar`, `instQuasiQuandlePlonkaSum`, `PlonkaIndex`, `PlonkaFiber`, `plonkaDecompBundle`, `plonkaDecompEquiv`, `exists_plonkaSum_of_condStar_condTripleStar`, `conjPlonkaBundle`, `corePlonkaBundle`, `conjPlonkaEquiv`, `corePlonkaEquiv`, `not_exists_plonkaSum_idemMapQuasiRack`, `not_exists_plonkaSum_cliffordDeformed`, `not_exists_plonkaSum_rem218Three`, `plonkaDerivedSolBundle`, `plonkaSum_derivedMap_eq_strongSemilatticeSol`, `plonkaSum_derivedMap_formula` |
