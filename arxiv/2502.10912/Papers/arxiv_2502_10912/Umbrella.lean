/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10912.PartialPerm
public import Papers.arxiv_2502_10912.Models
public import Papers.arxiv_2502_10912.Prelim
public import Papers.arxiv_2502_10912.Magyar
public import Papers.arxiv_2502_10912.StandardForm
public import Papers.arxiv_2502_10912.Shareshian
public import Papers.arxiv_2502_10912.GeneratingFunctions
public import Papers.arxiv_2502_10912.MonoidBackground
public import Papers.arxiv_2502_10912.MonoidProps
public import Papers.arxiv_2502_10912.MonoidAction
public import Papers.arxiv_2502_10912.MonoidIntertwine
public import Papers.arxiv_2502_10912.MonoidRootTypes
public import Papers.arxiv_2502_10912.ExoticMonoid
public import Papers.arxiv_2502_10912.Examples

/-!
# Orbits on a Product of Two Flags and a Line and the Bruhat Order, I

Formalization of Mark Colarusso and Sam Evens, *Orbits on a product of two flags and a line and
the Bruhat order, I* (`arXiv:2502.10912v2`, *Journal of Pure and Applied Algebra*, 2025,
DOI: `https://doi.org/10.1016/j.jpaa.2025.108100`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Scope & Module Overview

All mathematical declarations live in `namespace Papers.arxiv_2502_10912`, stated on the
canonical complete flag variety `Module.CompleteFlag`, projectivization `Projectivization`,
upper-triangular Borel subgroup `TauCeti.upperTriangularGroup`, Coxeter system
`TauCeti.permCoxeterSystem`, and enumerative carriers `Combinatorics.ListPartition`,
`Papers.arxiv_2502_10912.ResidualListPartition`, and
`Papers.arxiv_2502_10912.StrictPartialPerm`.

`Module.CompleteFlag` is equipped with the coinduced affine Zariski topology
`completeFlagZariskiTopology` rather than an algebraic-scheme structure; accordingly,
algebraic-variety dimension assertions in Section 5 (`Sinew.tex:1375,1406,1651`) are formalized via
Zariski open-dense inclusions and $M$-stabilizer / homogeneous-set equivalence
(`stabilizer_swapGL_eq_of_torusNormalized`, `orbitEquiv_swapGL_of_torusNormalized`) rather than
scheme Krull dimension.

* `Papers.arxiv_2502_10912.PartialPerm` — Section 4: residual (pointed)
  list partitions `ResidualListPartition`, literal `(σ, L)` pair carrier
  `listPartitionWithListOfLength`, strictly partial permutations `StrictPartialPerm`
  (`\mathcal{I}_n`), and formal exponential generating function identities.
* `Papers.arxiv_2502_10912.Models` — Section 4: Example `\label{ex:PIL31}`,
  numerical tables `\label{ex:formulatable}` and `\label{ex:firstsix}` (OEIS A070779), complex
  formal exponential generating function identities,
  and the `i = n` boundary disproof and repair for Equation `\label{eq:PILwithlist}`
  (documented under `## Formalization Notes` in `Papers/arxiv_2502_10912/README.md`).
* `Papers.arxiv_2502_10912.Prelim` — Sections 1 & 2: shifted standard flag
  `\mathcal{E}^i`, shifted Borel subgroup `B^i`,
  line stabilizer `S_i = B ∩ B^i`, Zariski irreducibility of `S_i`, top-left Borel subgroup
  `B_{n-1}`, and the orbit reductions `\label{eq:Gdeltacorres}`, and `\label{eq:allthecorres}`
  bridging
  `G_Δ \ (Fl_n × Fl_n × P^{n-1})`, `B \ (Fl_n × P^{n-1})`, and `\bigsqcup_i S_i \ Fl_n`.
* `Papers.arxiv_2502_10912.Magyar` — Section 3 & Section 4:
  Magyar's parametrization of `B`-orbits on `Fl_n × P^{n-1}` by decorated
  permutations, `i`-decorated permutations `\widehat{Σ}_n(i)`, and
  Proposition `\label{p:strictly}` equating `G_Δ`-orbits with strictly partial permutations
  `\mathcal{I}_n`.
* `Papers.arxiv_2502_10912.StandardForm` — Section 3: hat vectors
  `\hat{e}_j = e_j + e_i`, `i`-standard form, the cycle `\tau_Δ`, Theorem `\label{thm:istd}`
  (existence and uniqueness of a flag in
  `i`-standard form in every `S_i`-orbit), and Remark `\label{r:usual}` recovering
  `B_{n-1}`-standard form at `i = n`.
* `Papers.arxiv_2502_10912.Shareshian` — Section 3: associated coordinate flags
  `\tilde{\mathcal{F}}` and `\mathcal{F}^i`, geometric `i`-Shareshian
  pairs, the `i`-Shareshian map `\mathrm{Sh}_i`, and standardized `i`-Shareshian
  pairs.
* `Papers.arxiv_2502_10912.GeneratingFunctions` — Section 4: Remark
  `\label{r:stdflagpil}`, Proposition `\label{p:countSi}`, Proposition `\label{p:egfforSi}`,
  Theorem `\label{thm:bigegf}`, Proposition `\label{p:nextone}`, Corollary `\label{c:Sirecursion}`,
  and geometric specializations of Examples `\label{ex:formulatable}` and `\label{ex:firstsix}`.
* `MonoidBackground` — Section 5.1: minimal parabolic subgroups `P_k`, `\mathbb{P}^1`-fiber bundles,
  Zariski-open orbit theorem, fiber subgroup `H(α, F) ≤ GL_2(K)`, and root types
  (`complexStable`, `noncompactImaginary`, `real`, `complexUnstable`, `compactImaginary`).
* `Papers.arxiv_2502_10912.MonoidProps` — Section 5.1: complex-stable
  and noncompact-imaginary fiber decompositions and open-orbit monoid action formulas (with
  torus-normalization analysis under `## Formalization Notes` in
  `Papers/arxiv_2502_10912/README.md`), Borel and shifted-Borel
  root types, and finiteness and local closedness of `S_i`-orbits.
* `Papers.arxiv_2502_10912.MonoidAction` — Section 5.2 (`\label{eq:secondfactormonoid}`--
  `\label{r:extended}`): right and left extra-root (`\mathfrak{S}_i`) geometric monoid actions on
  `S_i \ Fl_n`, extended monoid action, and the `i = n` identification
  of `\mathrm{Stab}_{P_k}([e_n])` with `P_k^{n-1} \cdot Z(GL_n)`.
* `Papers.arxiv_2502_10912.MonoidIntertwine` — Section 5.3 (`\label{eq:Wmonoidact}`--
  `\label{eq:theyintersect}`): Weyl monoid actions, twisted Coxeter order on `(W, T^i)`,
  restricted diagonal monoid action, and Theorems
  `\label{thm:intertwine}` and `\label{thm:intromonoid}` (`\mathrm{Sh}_i`-intertwining and
  `\mathcal{S}p_i`-invariance).
* `Papers.arxiv_2502_10912.MonoidRootTypes` — Section 5.3: Theorem `\label{thm:intertwine}`
  parts (1)--(3) (right, left, and unified extended root-type trichotomies).
* `Papers.arxiv_2502_10912.ExoticMonoid` — Section 5.3: Remark `\label{r:exoticmonoid}` /
  Equation `\label{eq:firstSh}` (Zariski-openness `B \cdot [e_i] \subset P_{i-1} \cdot [e_i]`,
  geometric exotic left action `stabExoticLeftMonoidOp` by `\alpha_{i-1}`, intertwining
  `shareshianMap_stabExoticLeftMonoidOp`, root-type classification, and combinatorial preservation
  of `i`-Shareshian pairs under `\alpha_{i-1}` and `\alpha_1^i`; geometric construction of
  `\alpha_1^i` is deferred to the sequel paper as noted in `\label{r:exoticmonoid}`).
* `Papers.arxiv_2502_10912.Examples` — Section 5.3 Example 5.9 (`\label{ex:S2orbits}`, Figure 1:
  all `9` standardized `2`-Shareshian pairs `a_1, ..., a_9`, all `12` monoid edges including
  geometric `stabExoticLeftMonoidOp` and `HasLeftRootType`, and `2` Bruhat-only green edges
  verified over `\mathbb{C}`) and a multi-hat (`|Δ| = 3`) witness at `n = 4`.
-/

public section

namespace Papers.arxiv_2502_10912

end Papers.arxiv_2502_10912
