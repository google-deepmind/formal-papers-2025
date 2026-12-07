# Formalization of *Braided dynamical groups, the dynamical Yang-Baxter equation and related structures*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `DynGpYBE-final.tex` of `arXiv:2509.21708v1` (Bai, Guo, Sheng, and Wang, *Braided dynamical groups, the dynamical Yang-Baxter equation and related structures*), using the compiled environment numbering in which `Remark` shares the section-level `[thm]` counter.

---

### 1. Examples 2.8, 4.2, and 5.8 over `ℝ` (`ex-d-group-R`, `d-post-group-R`, and Section 5 real example)

- **Source location (`arXiv:2509.21708v1`)**: `DynGpYBE-final.tex`, lines 565–582 (Example 2.8, `ex-d-group-R`), lines 1378–1384 (Example 4.2, `d-post-group-R`), and lines 1925–1928 (Example 5.8).
- **Note**: On `G = ℝ` and `Λ = ℝ` with `φ(λ, a) = λ(λ a + 1)`, `a ▷_λ b = (λ a + 1)^2 b`, and `a ∘_λ b = a + (λ a + 1)^2 b`, the claimed inverse `-a / (λ a + 1)^2` divides by zero whenever `λ a + 1 = 0`. In particular, at `λ = 1` and `a = -1`, `(-1) ∘_1 b = -1` for all `b ∈ ℝ`, so `-1` has no `∘_1`-inverse and `L^{▷_1}_{-1}` is the constant zero map (not bijective). Thus the triple over `(ℝ, Λ = ℝ)` is a weak dynamical post-group (and sub-adjacent dynamical monoid), rather than a dynamical group, dynamical post-group, or dynamical skew brace.
- **Lean counterexamples** (`Papers/arxiv_2509_21708/ConstExamples.lean`):
  - `erratum_ex28_real_no_inv`
  - `erratum_ex28_real_not_dynGroup`
  - `erratum_ex42_real_rhd_not_bijective`
- **Repaired formalization** (`Papers/arxiv_2509_21708/ConstExamples.lean`):
  - `exRealWeakDynPostGroup` formalizes the weak dynamical post-group and dynamical monoid that do hold over `(ℝ, Λ = ℝ)`.
  - `ringIdealDynGroup`, `ringIdealDynPostGroup`, and `ringIdealDynSkewBrace` formalize the same formulas over any commutative ring `R` and parameter subset `S ⊆ R` closed under `λ ↦ λ(λ a + 1)` on which `λ a + 1` is always a unit, instantiated concretely on `R = ZMod 8` with `S = {0, 2, 4, 6}` (`exZMod8DynGroup`, `exZMod8DynPostGroup`, `exZMod8DynSkewBrace`, proven non-constant in `exZMod8DynGroup_not_isConstant`).

---

### 2. Proposition 2.22 (`com-solution`): compatible actions and the dynamical Yang-Baxter equation

- **Source location (`arXiv:2509.21708v1`)**: `DynGpYBE-final.tex`, lines 764–831 (Proposition 2.22, `com-solution`).
- **Note**: Two issues occur in the statement and proof of Proposition 2.22:
  1. In the final step of the proof (line 830), `(h ∘_λ k) ∘_λ g = (s ∘_λ v) ∘_λ w` together with `h = s` and `g = w` is canceled to conclude `k = v`. After left-canceling `h = s`, one obtains `k ∘_{φ_G(λ, h)} g = v ∘_{φ_G(λ, h)} g`, but in a non-constant dynamical group right cancellation holds only when `φ_G(φ_G(λ, h), k) = φ_G(φ_G(λ, h), v)`. Without an extra source-compatibility condition on `R`, the three equations `compatible-action-1`–`compatible-action-3` (and weight-zero compatibility) do not imply the dynamical Yang-Baxter equation: an explicit morphism `R` on the dynamical group of Example 2.9 satisfies weight-zero and all three compatible-action equations yet fails the DYBE at `(λ₁, 0, 1, 0)`.
  2. Proposition 2.22 assumes only that `R : G ⊗ G → G ⊗ G` is a morphism of dynamical sets (not an isomorphism), whereas Definition 2.2 (`defi:dYBE`) requires a solution of the DYBE to be a bijective morphism. Even on the trivial constant dynamical group `ℤ/2ℤ`, `R(λ, a, b) = (0, a + b)` satisfies weight-zero, `compatible-action-1`–`compatible-action-3`, and the DYBE identity, yet is not bijective.
- **Lean counterexamples** (`Papers/arxiv_2509_21708/FiniteExamplesAndErrata.lean`):
  - `erratum_prop222_weightZero`, `erratum_prop222_compat1`, `erratum_prop222_compat2`, `erratum_prop222_compat3`, and `erratum_prop222_dybe_fails` (on `exZ3DynGroup`).
  - `erratum_prop222_nonbij_weightZero`, `erratum_prop222_nonbij_compat1`–`3`, `erratum_prop222_nonbij_satisfiesDYBE`, `erratum_prop222_nonbij_not_bijective`, and `erratum_prop222_nonbij_not_solution` (on `zmod2DynGroup`).
- **Repaired formalization** (`Papers/arxiv_2509_21708/MatchedPairs.lean`):
  - `satisfiesDYBE_of_compatibleActions` proves the DYBE assuming the source-compatibility condition `φ_G(λ, R_λ(a, b ∘_{φ_G(λ, a)} c)_1) = φ_G(φ_G(λ, d), R_{φ_G(λ, d)}(e, c)_1)` where `(d, e) = R_λ(a, b)` (which holds automatically for constant dynamical groups via `satisfiesDYBE_of_compatibleActions_const` and for every braided dynamical group via `mp-d-groups-3`).
  - `isDYBESolution_of_compatibleActions` adds bijectivity of each `R_λ` to obtain a full DYBE isomorphism solution.

---

### 3. Theorem 2.25 (`braided-solution`) and Corollary 5.10 (`d-skew-brace-solution`): right non-degeneracy in the non-constant case

- **Source location (`arXiv:2509.21708v1`)**: `DynGpYBE-final.tex`, lines 858–891 (Theorem 2.25, `braided-solution`) and lines 1936–1942 (Corollary 5.10, `d-skew-brace-solution`).
- **Note**: Definition 2.2 (`defi:dYBE`, lines 505–509) defines a solution `R_λ(a, b) = (φ^λ_a(b), ψ^λ_b(a))` of the DYBE to be non-degenerate when both `φ^λ_a : G → G` and `ψ^λ_b : G → G` are bijective for every fixed `λ ∈ Λ` and `a, b ∈ G`. While `φ^λ_a` is always bijective for a braided dynamical group (with inverse `φ^{φ(λ, a)}_{ā^λ}`), the map `a ↦ ψ^λ_b(a) = a ↼^{φ(λ, a)} b` need not be bijective when `φ_G` is non-constant, because `φ(λ, a)` varies with `a`. On the dynamical post-group of Example 4.3 (equivalently the dynamical skew brace of Example 5.9 and its braided dynamical group via Theorem 4.11), at `λ = λ₂` and `b = 1` we have `ψ^{λ₂}_1(1) = 1 = ψ^{λ₂}_1(2)`. (By contrast, the induced quiver-theoretical solution `σ̂` on the groupoid `Q(G)` in Corollary 2.39 is genuinely fully non-degenerate, since right quiver non-degeneracy ranges over arrows with fixed target rather than fixed source `λ`.)
- **Lean counterexamples** (`Papers/arxiv_2509_21708/FiniteExamplesAndErrata.lean`):
  - `erratum_thm225_right_collision`
  - `erratum_thm225_not_nondegenerate`
  - `erratum_cor510_not_nondegenerate`
- **Amended formalization**:
  - `BraidedDynGroup.isLeftNondegenerateDYBE` (`MatchedPairs.lean`), `DynPostGroup.isLeftNondegenerateDYBE_RG` and `RelRotaBaxterOp.isLeftNondegenerateDYBE_RB` (`PostGroups.lean`), and `DynSkewBrace.isLeftNondegenerateDYBE_RG` (`SkewBraces.lean`) prove that every braided dynamical group / dynamical post-group / relative Rota-Baxter operator / dynamical skew brace produces a left non-degenerate isomorphism solution of the DYBE.
  - `BraidedDynGroup.isNondegenerateDYBE_of_isConstant`, `DynPostGroup.isNondegenerateDYBE_RG_of_isConstant`, `RelRotaBaxterOp.isNondegenerateDYBE_RB_of_isConstant`, and `DynSkewBrace.isNondegenerateDYBE_RG_of_isConstant` prove full DYBE non-degeneracy in the constant case.
  - `braidedDynGroup_isNondegenerateQuiverYBE` (`BraidedGroupoids.lean`) proves full quiver-theoretical non-degeneracy on `Q(G)` unconditionally.

---

### 4. Proposition 2.27: printed inverse formula in the groupoid `Q(G)`

- **Source location (`arXiv:2509.21708v1`)**: `DynGpYBE-final.tex`, lines 924–931 (Proposition 2.27, specifically line 929).
- **Note**: Line 929 prints `inv(λ, a) = (λ, ā^λ)`. Because `(λ, a)` has source `λ` and target `φ_G(λ, a)`, its groupoid inverse must have source `φ_G(λ, a)` and target `λ`. Whenever `φ_G(λ, a) ≠ λ` (for instance, in Example 2.9 at `(λ₁, 1)`, where `φ(λ₁, 1) = λ₃ ≠ λ₁`), `(λ, ā^λ)` is not composable on the right with `(λ, a)`. The correct inverse arrow is `inv(λ, a) = (φ_G(λ, a), ā^λ)`.
- **Lean counterexample** (`Papers/arxiv_2509_21708/FiniteExamplesAndErrata.lean`):
  - `erratum_prop227_printed_inv_source_ne_target`
- **Repaired formalization** (`Papers/arxiv_2509_21708/Groupoids.lean`):
  - `dynGroupToGroupoid` defines `inv ⟨a, ha⟩ : μ ⟶ λ` using `⟨G.inv l a, _⟩`, corresponding to `(φ_G(λ, a), ā^λ)`.

---

### 5. Section 3 pullback dynamical group and Theorem 3.7 (`rRBO-fac`)

- **Source location (`arXiv:2509.21708v1`)**: `DynGpYBE-final.tex`, lines 1278–1330 (pullback formulas at lines 1278–1296 and Theorem 3.7, `rRBO-fac`).
- **Note**: Two issues occur in the pullback formulas preceding Theorem 3.7:
  1. Line 1281 defines `(x, a) *^B_λ (y, b) = (ξ^λ_B)⁻¹(ξ^λ_B(x, a) ⋊_λ ξ^λ_B(y, b))`, evaluating the second `ξ_B` at `λ` instead of at the shifted parameter `μ = φ̃_B(λ, x, a) = φ_G(λ, B(x) ∘_λ a)`, and line 1294 similarly applies `(ξ^λ_B)⁻¹` instead of `(ξ^μ_B)⁻¹` to the semidirect inverse. Because `ξ_B` is an isomorphism of dynamical sets (`(ξ_B)_λ(x, a) = (x, B(x) ∘_λ a)`), the pullback multiplication must apply `ξ^μ_B` to the second factor. With the printed formula using `ξ^λ_B(y, b)`, even when `B = id` on the sub-adjacent action of Example 4.3 (which is a relative Rota-Baxter operator by Proposition 4.10), the printed operation violates both morphism compatibility (`φ̃_B(λ₁, (0, 1) * (2, 1)) = λ₁ ≠ λ₃ = φ̃_B(φ̃_B(λ₁, (0, 1)), (2, 1))`) and dynamical associativity (at `(λ₁, (0, 1), (0, 1), (1, 0))`: `(1, 1) ≠ (1, 0)`).
  2. Line 1291 writes `e = ξ_B⁻¹(e_H, e_G) = (e_H, B(e_H)⁻^λ)` for an arbitrary map `B : H → G`, which depends on `λ` unless `B(e_H) = e_G` (for instance, for `B(x) = 1` on Example 2.9, `1⁻^{λ₁} = 1 ≠ 2 = 1⁻^{λ₂}`). When `B(e_H) = e_G` (which holds automatically for every relative Rota-Baxter operator by Lemma 3.4 when `Λ` is nonempty), `(e_H, e_G)` is a `λ`-independent unit.
- **Lean counterexamples** (`Papers/arxiv_2509_21708/FiniteExamplesAndErrata.lean`):
  - `erratum_pullback_printed_morphism_fails`
  - `erratum_pullback_printed_assoc_fails`
  - `erratum_pullback_printed_not_dynGroup`
  - `erratum_pullback_unit_depends_on_lambda`
- **Repaired formalization** (`Papers/arxiv_2509_21708/RotaBaxter.lean`):
  - `pullbackMul`, `pullbackInv`, `pullbackDynGroup`, and `pullbackIsoSemidirect` pull back `semidirectDynGroup Φ` along `xiEquiv` using the shifted parameter `pullbackPhi G H B l p`.
  - `pullbackDynGroup_isFactorization_iff` (for any `B` with `B(e_H) = e_G`) and `isRelRotaBaxterOp_iff_pullback_factorization` (under `[Nonempty Λ]`, without assuming `B(e_H) = e_G` in advance) establish the exact if-and-only-if factorization characterization of Theorem 3.7.

---

### 6. Definition 4.1 (`d-skew-brace`): missing structure-map compatibility axioms for dynamical post-groups

- **Source location (`arXiv:2509.21708v1`)**: `DynGpYBE-final.tex`, lines 1356–1376 (Definition 4.1, `d-skew-brace`), Lemma 4.4 (lines 1446–1459), and Theorem 4.6 (`sub-adj-d-group`, lines 1472–1521).
- **Note**: Definition 4.1 equips a dynamical set `(G, Λ, φ_G)` with `{·_λ}` and `{▷_λ}` satisfying `d-post-group1` and `d-post-group2` (and bijectivity of `a ▷_λ -`), without imposing any compatibility between `φ_G` and either `e_G` or `a ·_λ (a ▷_λ b)`:
  1. Without `φ_G(λ, e_G) = λ`, the proof of Lemma 4.4 (line 1458) cannot simplify `e_G ▷_{φ_G(λ, e_G)} c` to `e_G ▷_λ c`. On `G = (ℤ/3ℤ, +)` over `Λ = Bool` with `φ_G(_, _) = false`, `a ▷_false b = b`, and `a ▷_true b = -b`, all printed axioms of Definition 4.1 hold, yet `0 ▷_true 1 = 2 ≠ 1`, violating Lemma 4.4.
  2. Even when `φ_G(λ, e_G) = λ` is added, without `φ_G(λ, a ·_λ (a ▷_λ b)) = φ_G(φ_G(λ, a), b)` the sub-adjacent multiplication `a ∘_λ b = a ·_λ (a ▷_λ b)` fails to be a morphism of dynamical sets (eq. `phi-asso`). On `G = (ℤ/2ℤ, +)` over `Λ = Bool` with `φ_G(λ, 0) = λ`, `φ_G(λ, 1) = true`, and `a ▷_λ b = b`, all printed axioms of Definition 4.1 and `φ_G(λ, 0) = λ` hold, yet `φ_G(false, 1 ∘_false 1) = false ≠ true = φ_G(φ_G(false, 1), 1)`, violating Theorem 4.6.
- **Lean counterexamples** (`Papers/arxiv_2509_21708/ConstExamples.lean`):
  - `UnrepairedDynPostGroup`, `erratumDef41NoPhiOne`, and `erratum_def41_lemma44_fails`.
  - `erratumDef41NoPhiSubAdj`, `erratumDef41NoPhiSubAdj_phi_one`, and `erratum_def41_thm46_fails`.
- **Repaired formalization** (`Papers/arxiv_2509_21708/PostGroups.lean`):
  - Both `WeakDynPostGroup` and `DynPostGroup` include `phi_one : ∀ l, phi l one = l` and `phi_subAdj : ∀ l a b, phi l (dotMul l a (rhd l a b)) = phi (phi l a) b`, under which Lemma 4.4, Theorem 4.6, Theorem 4.15 (`DPG ≅ BDG`), and Theorem 5.7 (`DPG ≅ DSB`) hold unconditionally.

## Source & Attribution

- **Title**: *Braided dynamical groups, the dynamical Yang-Baxter equation and related structures*
- **Author(s)**: Chengming Bai, Li Guo, Yunhe Sheng, You Wang
- **Copyright**: Copyright © 2025 Chengming Bai, Li Guo, Yunhe Sheng, You Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.21708 (`arXiv:2509.21708v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and examples in Sections 2–5 of `arXiv:2509.21708v1` (`DynGpYBE-final.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms. All declarations live inside `namespace Papers.arxiv_2509_21708` and build directly on canonical `Mathlib` and `PaperLib` carriers (`CategoryTheory.Category`, `CategoryTheory.MonoidalCategory`, `CategoryTheory.Groupoid`, `CategoryTheory.Groupoid.vertexGroup`, `Quiver`, `CategoryTheory.Equivalence`, `Equiv.Perm`, `Group`, `ZMod`, `DihedralGroup`, `QuaternionGroup`, and `SkewLeftBrace`).

During formalization, six mathematical discrepancies were identified in `arXiv:2509.21708v1`. Each is documented in `## Formalization Notes` with compiling counterexamples and sharp amended statements formalized alongside the paper's results:

1. **Examples 2.8, 4.2, and 5.8 over `ℝ`**: inversion and bijectivity fail when `λ a + 1 = 0` (e.g. `λ = 1, a = -1`); the formulas define a weak dynamical post-group over `ℝ` and genuine dynamical groups, post-groups, and skew braces over any commutative ring subset where `1 + λ a` is invertible (instantiated on `ℤ/8ℤ` with `Λ = 2ℤ/8ℤ`).
2. **Proposition 2.22 (`com-solution`)**: right cancellation fails in non-constant dynamical groups and the three compatible-action equations do not force bijectivity; adding source-compatibility yields the DYBE (automatic for constant dynamical groups and braided dynamical groups), and adding bijectivity yields an isomorphism solution.
3. **Theorem 2.25 (`braided-solution`) and Corollary 5.10 (`d-skew-brace-solution`)**: non-constant braided dynamical groups and dynamical skew braces always yield left non-degenerate isomorphism solutions of the DYBE (and fully non-degenerate quiver-theoretical solutions on `Q(G)`), while full DYBE non-degeneracy holds in the constant case and fails on Example 4.3 / Example 5.9.
4. **Proposition 2.27**: the printed groupoid inverse `inv(λ, a) = (λ, ā^λ)` is amended to `(φ_G(λ, a), ā^λ)`.
5. **Section 3 pullback dynamical group and Theorem 3.7 (`rRBO-fac`)**: the pullback product and inverse require evaluating `ξ_B` at the shifted parameter `φ̃_B(λ, x, a)` rather than `λ`, and unit `λ`-independence requires `B(e_H) = e_G` (automatic for relative Rota-Baxter operators when `Λ` is nonempty).
6. **Definition 4.1 (`d-skew-brace`)**: the compatibility axioms `φ_G(λ, e_G) = λ` and `φ_G(λ, a ·_λ (a ▷_λ b)) = φ_G(φ_G(λ, a), b)` are included so that Lemma 4.4 and Theorem 4.6 (`sub-adj-d-group`) hold.

## Section-to-Module Mapping

| Source Section (`arXiv:2509.21708v1`) | Results Covered | Lean Module |
|---|---|---|
| Sec. 2.1 & 2.2 (part 1) | `DSet_Λ` monoidal structure, DYBE (Def. 2.2), `Br(DSet_Λ)`, dynamical semigroups & groups (Def. 2.5), subgroups & homomorphisms (Def. 2.10), constant & trivial dynamical groups (Defs. 2.11, 2.13) | [`DynamicalSets.lean`](Papers/arxiv_2509_21708/DynamicalSets.lean) |
| Sec. 2.2 (part 2) | Matched pairs of dynamical groups (Def. 2.19), double `H ⋈ G` (Prop. 2.21), compatible actions & DYBE (Prop. 2.22, sharp), braided dynamical groups & `BDG` (Def. 2.24), DYBE solutions (Thm. 2.25, sharp) | [`MatchedPairs.lean`](Papers/arxiv_2509_21708/MatchedPairs.lean) |
| Sec. 2.3 (part 1) | Quivers `Quiv_Λ` & fully faithful monoidal embedding `Q : DSet_Λ ⥤ Quiv_Λ`, groupoid `Q(G)` (Prop. 2.27, repaired), bundles of groups & group bundles (Cor. 2.28), matched pairs of groupoids (Def. 2.30), vacant double groupoid (Prop. 2.31) | [`Groupoids.lean`](Papers/arxiv_2509_21708/Groupoids.lean) |
| Sec. 2.3 (part 2) | Matched pairs of groupoids from dynamical groups (Prop. 2.32), braided groupoids (Def. 2.33, Thm. 2.34), quiver-theoretical YBE & `Br(Quiv_Λ)` (Def. 2.35), Andruskiewitsch's theorem (Thm. 2.37), `Br(Q)` (Thm. 2.38), commutative square (Cor. 2.39) | [`BraidedGroupoids.lean`](Papers/arxiv_2509_21708/BraidedGroupoids.lean) |
| Sec. 3 | Dynamical semigroup/group actions (Def. 3.1), semidirect product `H ⋊_Φ G` (Prop. 3.2), relative Rota-Baxter operators (Def. 3.3, Lem. 3.4, Prop. 3.5), descendant dynamical group `H_B` (Prop. 3.6), repaired pullback & factorization theorem (Thm. 3.7), induced matched pair (Prop. 3.8) | [`RotaBaxter.lean`](Papers/arxiv_2509_21708/RotaBaxter.lean) |
| Sec. 4 | Weak dynamical post-groups, dynamical post-groups & pre-groups (Def. 4.1, repaired), unit laws (Lem. 4.4), `DPG` (Def. 4.5), sub-adjacent dynamical group `G_▷` (Thm. 4.6, Prop. 4.7, Rmk. 4.8), correspondence with rRBOs (Props. 4.9–4.10), `DPG → BDG` & DYBE solutions (Thm. 4.11, Cors. 4.12–4.13), `BDG → DPG` (Prop. 4.14), category isomorphism `DPG ≅ BDG` (Thm. 4.15) | [`PostGroups.lean`](Papers/arxiv_2509_21708/PostGroups.lean) |
| Sec. 5 | Dynamical skew braces & braces (Def. 5.1, unit coincidence), inverse identity (Lem. 5.3), `DSB` (Def. 5.4), `DPG ↔ DSB` (Props. 5.5–5.6), category isomorphisms `DPG ≅ DSB ≅ BDG` (Thm. 5.7), DYBE solutions (Cor. 5.10, sharp), canonical `SkewLeftBrace` bridge | [`SkewBraces.lean`](Papers/arxiv_2509_21708/SkewBraces.lean) |
| Sec. 2.2, 4.1, 5 (constant/ring examples & Formalization notes 1, 6) | Examples 2.14–2.18, repaired ring-ideal family for Examples 2.8, 4.2, and 5.8 (instantiated on `ℤ/8ℤ` and weak post-group on `ℝ`), counterexamples for Formalization notes 1 and 6 | [`ConstExamples.lean`](Papers/arxiv_2509_21708/ConstExamples.lean) |
| Sec. 2.2, 2.3, 4.1, 5 (`ℤ/3ℤ` examples & Formalization notes 2–5) | Examples 2.9, 2.29, 4.3, and 5.9 on `ℤ/3ℤ`, non-vacuity and Cor. 2.39 square check on non-constant objects, counterexamples for Formalization notes 2, 3, 4, and 5 | [`FiniteExamplesAndErrata.lean`](Papers/arxiv_2509_21708/FiniteExamplesAndErrata.lean) |
| Package entrypoint | Re-exports all nine submodules | [`../arxiv-2509.21708.lean`](Papers/arxiv_2509_21708/) |
