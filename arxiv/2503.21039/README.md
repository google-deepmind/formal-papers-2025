# A Dynamic Model of Congestion (`arXiv:2503.21039v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below refer to compiled statements and proofs in `main.tex` (`arXiv:2503.21039v1`, 2025-03-26). Every discrepancy is witnessed by a compiled Lean theorem on canonical carriers satisfying all standing assumptions of the preprint, paired with a sharp amended theorem under standard Lean axioms.

---

### 1. Section 3.1, Lemma `\label{lem:pi}` (`main.tex` lines 605–611)

- **Note**: The necessity direction of `\label{lem:pi}` asserts that `⋃_{f ∈ M} Π(f⁺, f⁻) = Π(G, M)` implies `M ⊆ {f ∈ ℝ^N | f⁺, f⁻ ∈ 𝒫(N)}`. When `M` contains a vector `f` outside the range of `γ ↦ π⁻[γ] - π⁺[γ]` on `𝒫(N × N)` (for instance `f₀ = (2, -2)` on `Fin 2`), both sides equal `∅` while `f₀⁺(0) = 2 ∉ [0, 1]`.
- **Counterexample**: [`lem_pi_literal_counterexample`](Papers/arxiv_2503_21039/Smirnov.lean)
- **Formalized statement**: [`iUnion_piCouplings_posPart_negPart_eq_iff`](Papers/arxiv_2503_21039/Smirnov.lean), restricting the necessity condition to elements `f ∈ M` realized as `π⁻[γ] - π⁺[γ]` for some `γ ∈ 𝒫(N × N)` (with [`iUnion_piCouplings_posPart_negPart_eq_of_subset`](Papers/arxiv_2503_21039/Smirnov.lean) giving the sufficient direction).

---

### 2. Section 3.3, System `\label{eq:capacity}` (`main.tex` lines 958–967)

- **Note**: The KKT system `\label{eq:capacity}` omits the scalar Lagrange multiplier `c ∈ ℝ` associated with the affine constraint `∑_{x ∈ S⁻} div i(x) = 1`, writing `min(div i, -u) = 0` on `S⁻`. On a two-vertex one-edge digraph with convex `C¹` quadratic potential `H(i) = (1/2) (i e₀)²` (`quadPot G`), the unique minimizer `i* ≡ 1` admits no multiplier `u` solving the unshifted system.
- **Counterexample**: [`capacity_kkt_literal_counterexample`](Papers/arxiv_2503_21039/Beckmann.lean)
- **Formalized statement**: [`beckmannMinimizers_capacity_iff`](Papers/arxiv_2503_21039/Beckmann.lean), restoring `c : ℝ` in `min(divFlow i x, c - u x) = 0` on `S⁻`.

---

### 3. Section 3.4, Corollary `\label{cor:beckeq_to_wareq}` (`main.tex` lines 1023–1025)

- **Note**: For a constitutive solution `(i, u)` of `min(i, ∇H(i) - Du) = 0`, assuming only `i[q] ≤ i` neither forces `q` to be a Wardrop equilibrium for `g = ∇H` when `H` is convex (unless `div i[q] = div i` or `∇H(i[q]) = ∇H(i)` holds), nor suffices when `H` is merely `C¹` with `0 ≤ ∇H` even if `div i[q] = div i`.
- **Counterexamples**: [`cor_beckeq_to_wareq_convex_counterexample`](Papers/arxiv_2503_21039/Beckmann.lean) (convex `H`, `div i[q] ≠ div i`) and [`cor_beckeq_to_wareq_nonconvex_counterexample`](Papers/arxiv_2503_21039/Beckmann.lean) (nonconvex `C¹` `H` with `0 ≤ ∇H` and `div i[q] = div i`).
- **Amended statements**: [`isGeodesic_support_of_constitutive_le`](Papers/arxiv_2503_21039/Beckmann.lean) (`gradWithin H i`-geodesic support), [`isWardropEquilibrium_of_constitutive_eq_cost`](Papers/arxiv_2503_21039/Beckmann.lean) (when `gradWithin H (edgeFlow q) = gradWithin H i`), and [`mem_wardropEquilibria_of_constitutive_convex`](Papers/arxiv_2503_21039/Beckmann.lean) (convex `H` with `divFlow (edgeFlow q) = divFlow i`).

---

### 4. Section 3.5, Symmetrized Weight and Corollary `\label{cor:ext}` (`main.tex` lines 1147–1165, 1232–1238)

- **Note**: The definition of `Sym_S[ξ]` sets `Sym_S[ξ](e) := ξ(e)` for all `e ∈ E` and only uses `-ξ(-e)` on `Sym_S(E) \ E`. When an edge `e ∈ E \ {i > 0}` already has its reverse `-e ∈ {i > 0}`, the literal definition ignores `-ξ(-e)`, so `NonnegLoopCond (symWeight {0 < i} ξ)` does not guarantee existence of a multiplier `u` solving `min(i, ξ - Du) = 0` even on an undirected 3-vertex graph.
- **Counterexample**: [`cor_ext_literal_counterexample`](Papers/arxiv_2503_21039/Symmetrization.lean)
- **Amended definitions and theorems**: [`symWeightRepaired`](Papers/arxiv_2503_21039/Symmetrization.lean) (taking `min (ξ e) (-ξ (-e))` when `e ∈ E` and `-e ∈ S`), [`constitutive_iff_gradNode_le_symWeightRepaired`](Papers/arxiv_2503_21039/Symmetrization.lean), and [`exists_constitutive_multiplier_iff`](Papers/arxiv_2503_21039/Symmetrization.lean) (agreeing identically with literal `symWeight` when `∀ e ∈ S, ¬ G.Adj e.dst e.src` via [`symWeightRepaired_eq_symWeight_of_asymm`](Papers/arxiv_2503_21039/Symmetrization.lean)).

---

### 5. Section 3.6, Lemma `\label{lem:cons_rel}` (`main.tex` lines 1274–1277)

- **Note**: For strictly convex `H ∈ C¹(ℝ^E_{≥ 0})`, the assertions `H* ∈ C¹(Dom H*)` and `min(i, ∇H(i) - ξ) = 0 ↔ i = ∇H*(ξ)` can fail at boundary points of `Dom H*`, where `∂H*(ξ)` may be empty and `H*` fails to be differentiable within `Dom H*` (e.g. `H(x) = x + (1 + x)⁻¹` at `ξ₀ = 1`).
- **Counterexample**: [`lem_cons_rel_boundary_counterexample`](Papers/arxiv_2503_21039/Elliptic.lean)
- **Amended statements**: [`contDiffOn_one_edgeConjugate_interior`](Papers/arxiv_2503_21039/Elliptic.lean) and [`constitutive_iff_eq_grad_edgeConjugate_of_mem_interior`](Papers/arxiv_2503_21039/Elliptic.lean) on `interior (Dom H*)`, alongside the global subdifferential characterization [`constitutive_iff_mem_subdifferential_edgeConjugate`](Papers/arxiv_2503_21039/Elliptic.lean).

---

### 6. Section 3.6.4, Very Degenerate Operators (`main.tex` line 1405)

- **Note**: On an undirected graph with even `ξ > 0`, the literal expression `div(1_{|Du| > ξ} |Du - ξ|^{p - 2} (Du - ξ))` does not coincide with `div(max(Du - ξ, 0)^{p - 1})`, because on edges where `Du < -ξ` the factor `Du - ξ` adds instead of cancelling.
- **Counterexample**: [`veryDegenerate_literal_counterexample`](Papers/arxiv_2503_21039/Elliptic.lean)
- **Amended identity**: [`veryDegenerateOperator_eq_sum_of_isUndirected`](Papers/arxiv_2503_21039/Elliptic.lean).

---

### 7. Section 4.1, System `\label{eq:min_time_mfg}` (`main.tex` lines 1653–1662)

- **Note**: System `\label{eq:min_time_mfg}` introduces an unconstrained multiplier `u₊ ∈ ℝ^{N^T}` in `min(-div i, u + u₊) = 0` on `S × {1, ..., T}` (and restricts the `t = 0` complementarity to `S × {0}` rather than all `N × {0}`). Without omitting `u₊` (setting `u₊ := 0`, which enforces `0 ≤ u` on `S × {1, ..., T}`), non-minimizers satisfy `\label{eq:min_time_mfg}` even for strictly convex `C¹` potentials.
- **Counterexample**: [`min_time_mfg_literal_counterexample`](Papers/arxiv_2503_21039/DynamicKKT.lean)
- **Amended statements**: [`dynamic_min_time_mfg_kkt_necessity`](Papers/arxiv_2503_21039/DynamicKKT.lean) and [`dynamic_min_time_mfg_kkt_iff`](Papers/arxiv_2503_21039/DynamicKKT.lean), setting `u₊ := 0` (enforcing `min(-div i, u) = 0`, hence `0 ≤ u`, on `S × {1, ..., T}`) and placing the `t = 0` complementarity on all `V × {0}`.

---

### 8. Section 4.2, Deposit Projection Lemma (`main.tex` lines 1802–1807)

- **Note**: The lemma asserts `ι[π[γ[q']]] = γ[Ω[q']]` assuming only that `q'` is supported on paths in `G^T` starting in `N × {0}`. Since deposit edges in `E^ω` originate only at `N × {1, ..., T}`, trivial length-0 walks `Walk.nil (x, 0)` start at `N × {0}` yet possess no deposit lift `Ω(w')`.
- **Counterexample**: [`depositPlanInc_timeProjPlan_transportPlan_trivial_walk_counterexample`](Papers/arxiv_2503_21039/TimeExtended.lean)
- **Formalized statement**: [`depositPlanInc_timeProjPlan_transportPlan`](Papers/arxiv_2503_21039/TimeExtended.lean), requiring `w'.src.2 = 0 ∧ 1 ≤ w'.dst.2.val` on the support of `q'`.

---

### 9. Section 4.3, Theorem `\label{thm:main}` (`main.tex` lines 1869–1878)

- **Note**: Theorem `\label{thm:main}` prints `ι_ω^T[u] = A_{1,+}^T[u₁] - A_{2,+}^T[u₂]` with a positive sign. Because the divergence constraint contains `-ι_ω^T[div i]` (`A_{k,-}[ι_0^T[div i]] - A_{k,+}[ι_ω^T[div i]]`), the integration-by-parts sign requires `ι_ω^T[u] = -(A_{1,+}^T[u₁] - A_{2,+}^T[u₂])`.
- **Counterexample**: [`thm_main_literal_sign_counterexample`](Papers/arxiv_2503_21039/DynamicKKT.lean)
- **Amended statements**: [`dynamic_deposit_kkt_necessity`](Papers/arxiv_2503_21039/DynamicKKT.lean) and [`dynamic_deposit_kkt_sufficiency_of_convex`](Papers/arxiv_2503_21039/DynamicKKT.lean).

---

### 10. Section 4.3, Simplified Minimal-Time MFG System on `G^{T,ω}` (`main.tex` lines 1936–1942)

- **Note**: The simplified equations for `M^ω(S) = {ι_0^T[μ] - ι_ω^T[ν] | ν = 0 in N \ S}` omit the multiplier boundary condition `u|_{S × {ω}} = 0` and restrict `min(i, ∇H(i) - Du) = 0` from `E^{T,ω}` to `E^T`, admitting non-minimizers even for strictly convex `C¹` potentials.
- **Counterexample**: [`deposit_min_time_mfg_literal_counterexample`](Papers/arxiv_2503_21039/DynamicKKT.lean)
- **Formalized statement**: [`dynamic_deposit_min_time_mfg_iff`](Papers/arxiv_2503_21039/DynamicKKT.lean).

---

### 11. Section 4.4, Theorem `\label{thm:fin_prop2}` (`main.tex` lines 1956–2001)

- **Note**: Theorem `\label{thm:fin_prop2}` omits the disjoint-support hypothesis `{μ > 0} ∩ {ν > 0} = ∅`. When `{μ > 0}` and `{ν > 0}` intersect (e.g. `μ = ν = 1` on a one-vertex digraph with a self-loop and `T = 1`, `H(j, t) = j(e)`), `diam_1({μ > 0}, {ν > 0}) = 0` while a solution remains active at `t = 1`.
- **Counterexample**: [`thm_fin_prop2_counterexample_non_disjoint`](Papers/arxiv_2503_21039/DynamicFiniteProp.lean)
- **Amended statements**: [`dynamic_finite_propagation`](Papers/arxiv_2503_21039/DynamicFiniteProp.lean) and [`dynamic_finite_propagation_sup`](Papers/arxiv_2503_21039/DynamicFiniteProp.lean), restoring `Disjoint {x | 0 < μ x} {y | 0 < ν y}`.

---

### 12. Section 5.1, Lemma `\label{lem:obs}` (`main.tex` lines 2197–2202)

- **Note**: Lemma `\label{lem:obs}` states the equality of Beckmann and obstacle minimizers assuming only strict monotonicity in `i_{ab}` (`H(i + h) > H(i)` for `h_{ab} > 0`), omitting continuity of `H(·, t)` on `ℝ^E_{≥ 0}`. A discontinuous potential satisfying strict monotonicity in `i_{ab}` can admit a non-monotone obstacle minimizer with strictly lower obstacle energy than every feasible Beckmann flow.
- **Counterexample**: [`lem_obs_discontinuous_counterexample`](Papers/arxiv_2503_21039/OneRoad.lean)
- **Amended statements**: [`oneRoad_obstacle_nonincreasing`](Papers/arxiv_2503_21039/OneRoad.lean) and [`oneRoad_beckmann_iff_obstacle`](Papers/arxiv_2503_21039/OneRoad.lean), restoring `ContinuousOn (fun j ↦ H j t) (orthant (Edge oneRoadDigraph))`.

---

### 13. Section 5.1.1, Lemma `\label{lem:obs3}` and Zero-Extension Corollary (`main.tex` lines 2276–2346)

- **Note**: While the forward implication from the obstacle Euler–Lagrange equation to the dynamic Beckmann constitutive relation holds as stated, the converse direction (`←`) fails when `∂_{ab} H(j, 0, t) ≠ 0`, because `dj ↦ H(j, |dj|, t)` has a kink at `dj = 0`. For `T = 2` and `H(a, b) = (1/2) a + b + 9 a b`, `j = (1, 1, 0)` satisfies the constitutive relations on `G^{T,ω}` yet violates the obstacle equation at `t = 1`.
- **Counterexample**: [`lem_obs3_backward_counterexample`](Papers/arxiv_2503_21039/OneRoad.lean)
- **Amended statements**: [`obstacle_eq_implies_constitutive`](Papers/arxiv_2503_21039/OneRoad.lean) (unconditional forward direction), [`obstacle_eq_iff_constitutive`](Papers/arxiv_2503_21039/OneRoad.lean), and [`oneRoad_zeroExt_constitutive_iff`](Papers/arxiv_2503_21039/OneRoad.lean) (full equivalence under `∂_{ab} H(j, 0, t) = 0`).

---

### 14. Section 5.2, System `\label{eq:eq_2roads2}` and Strict Convexity Note (`main.tex` lines 2651–2652, 2664)

- **Discrepancies**:
  1. In `\label{eq:eq_2roads2}` (lines 2651–2652), the linear waiting term `ε j_k` in `L` is differentiated with respect to `j_k` as `ε j_k` rather than `ε`. For `ε = 1/4`, `γ = 0`, `T = 2`, `m₁ = 1/2`, the unique minimizer satisfies `(-Δ) j_k + γ (-Δ) j_{1-k} + ε = Dα_k` (`α = 0`) and admits no multiplier solving the printed `ε j_k` equation.
  2. Line 2664 states that the problem is strictly convex in both variables if and only if `γ ∈ (0, 1)`. On the interior trajectory variables `(j₀(t), j₁(t))_{t=1}^{T-1}`, strict convexity holds for all `|γ| < 1`, including `γ = 0` (while on the full edge-flow orthant `ℝ^E_{≥ 0}`, `twoRoadQuadPot` is affine in waiting variables `i_{a_k a_k}` and never strictly convex).
- **Counterexample & exact characterizations**: [`twoRoadQuad_eq_2roads2_literal_counterexample`](Papers/arxiv_2503_21039/TwoRoads.lean), [`twoRoadQuadFunctional_strictConvexOn_iff`](Papers/arxiv_2503_21039/TwoRoads.lean), [`twoRoadQuadPot_strictConvexOn_iff_false`](Papers/arxiv_2503_21039/TwoRoads.lean).
- **Amended KKT characterization**: [`twoRoadQuad_kkt_iff`](Papers/arxiv_2503_21039/TwoRoadsBridge.lean).

---

### 15. Section 5.2.1, Proof of Lemma `\label{lem:2roads}` and Remark (`main.tex` lines 2704, 2708, 2726, 2743)

- **Discrepancies**:
  1. Lines 2704 and 2726 omit an overall factor of `2` in expanding `E` and `Q` around `(j₁*, j₂*)` and `(j₁⁰, j₂⁰)`, writing `(1/2) j₁² + (1/2) j₂² + γ j₁ j₂` instead of `j₁² + j₂² + 2 γ j₁ j₂`.
  2. Line 2708 (Case 1 of the proof of `\label{lem:2roads}`) claims that when `γ > 1` and `(j₁*, j₂*) ∉ (j₁⁺, j₁⁻) × (j₂⁺, j₂⁻)`, the bottom-left corner `(j₁⁺, j₂⁺)` must minimize `E` on `[j₁⁺, j₁⁻] × [j₂⁺, j₂⁻]`; for `ε = 6`, `γ = 2`, `[-1, 1] × [-4, 4]`, `(j₁*, j₂*) = (-1, -1)` lies outside the open box yet `E(1, -4) < E(-1, -4)`. (The statement of `\label{lem:2roads}` itself holds via [`existsUnique_isMinOn_twoRoadLocalEnergy`](Papers/arxiv_2503_21039/TwoRoadsLocal.lean).)
  3. Line 2743 (Remark, `ε = 0`, `γ > 1`, `ℓ₁ < ℓ₂`) states that the two symmetric minimizers are symmetric across the line `j₁ - j₂ = j₁* - j₂*`; in fact they are related by central inversion through the center `(j₁⁰, j₂⁰) = (j₁*, j₂*)`.
- **Counterexamples & exact theorems**: [`twoRoadLocalEnergy_case1_counterexample`](Papers/arxiv_2503_21039/TwoRoadsLocal.lean), [`twoRoadLocalEnergy_center_add`](Papers/arxiv_2503_21039/TwoRoadsLocal.lean), [`twoRoadLocalEnergy_crit_add`](Papers/arxiv_2503_21039/TwoRoadsLocal.lean), and [`twoRoadLocalEnergy_two_minimizers_of_eps_zero`](Papers/arxiv_2503_21039/TwoRoadsLocal.lean).

---

### 16. Section 6 (Appendix), Lemma `\label{lem:mp}` (`main.tex` lines 3614–3635)

- **Note**: Lemma `\label{lem:mp}` states that if `u(t) = 0` for some `t ∈ {(t₀ - 1), ..., (t₁ + 1)}`, then `u = 0` on `{t₀, ..., t₁}`. Boundary vanishing at `t₀` (or `t₁`) does not force `u ≡ 0` (e.g. `b = 1`, `t₀ = 0`, `t₁ = 2`, `u(t) = -t`).
- **Counterexample**: [`strong_maximum_principle_boundary_counterexample`](Papers/arxiv_2503_21039/Appendix.lean)
- **Formalized statement**: [`discrete_strong_maximum_principle`](Papers/arxiv_2503_21039/Appendix.lean) (and [`discrete_strong_maximum_principle_nat`](Papers/arxiv_2503_21039/Appendix.lean)), requiring an interior zero witness `t₀ < t₂ < t₁`.

## Source & Attribution

- **Title**: *A dynamic model of congestion*
- **Author(s)**: Hector Andres Chang-Lara, Sergio David Zapeta-Tzul
- **Copyright**: Copyright © 2025 Hector Andres Chang-Lara, Sergio David Zapeta-Tzul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21039 (`arXiv:2503.21039v1`, 2025-03-26); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, *"A dynamic model of congestion"* (`main.tex`, `arXiv:2503.21039v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatized megatheorems. All declarations live strictly inside `namespace Papers.arxiv_2503_21039`.

All formalizable compiled definitions, lemmas, propositions, theorems, corollaries, and algorithmic update properties from Sections 2–6 of `main.tex` (up to `\end{document}`) are proved, with `## Formalization Notes` documenting statement discrepancies discovered during formalization together with compiled Lean counterexamples and adjusted formulations. Uncompiled `%`-commented draft material in `main.tex` and external numerical plot scripts referenced in Section 5.2 (Figure 4) are outside scope.

## Canonical Upstream Carriers

* Graphs and walks: `Digraph V` (`Mathlib.Combinatorics.Digraph.Basic`) and `TauCeti.ArrowWalk G.AdjHom x y` (`TauCeti.Combinatorics.Digraph.ArrowWalk`).
* Affine Karush–Kuhn–Tucker / Farkas duality: `Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg` (`PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker`).
* Legendre–Fenchel conjugation, subdifferentials, and differentiability: `TauCeti.fenchelConjugate`, `TauCeti.subdifferential`, `TauCeti.fenchelConjugate_flip_fenchelConjugate_eq`, `StrictConvexOn.eq_of_mem_subdifferential`, and `TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient` (`TauCeti.Analysis.Convex.{Conjugate,Subdifferential,FenchelMoreau,Differentiability}`).

## Section-to-Module Mapping

| Source section (`main.tex`) | Module | Mathematical content |
|:--- |:--- |:--- |
| §§2.1–2.2, 2.4–2.5, 3.5, 6 | [`Basic.lean`](Papers/arxiv_2503_21039/Basic.lean) | Directed edges (`Edge`), walks (`Walk`), loop erasure, weighted lengths & distances (`edistWeight`, `signedDist`), transport plans, multiplicity-weighted `edgeFlow`, divergence (`divFlow`), discrete gradient (`gradNode`), integration by parts (`lem:5`), orthant calculus |
| §2.3 | [`Poincare.lean`](Papers/arxiv_2503_21039/Poincare.lean) | Orthant directional monotonicity, convex supporting tangent and variational inequalities, radial potential and Poincaré's lemma (`poincare_lemma_orthant`) |
| §§2.1–2.3 | [`GeodesicWardrop.lean`](Papers/arxiv_2503_21039/GeodesicWardrop.lean) | Dynamic programming & Pontryagin principle, geodesic support (`lem:char`), connectivity & simple geodesic profiles (`lem:connect`, `lem:exis_geo`, `cor:3`, `cor:existence`), Wardrop equilibria (`def:1`, `cor:1`), Beckmann–Wardrop equivalence (`thm:equiv_wardrop`, `cor:exis_wardrop`) |
| §§3.1–3.2 | [`Smirnov.lean`](Papers/arxiv_2503_21039/Smirnov.lean) | `PiDiv M`, coupling characterization (`lem:pi`), divergence–marginal identity (`lem:pitodiv`), Smirnov simple-path decomposition (`lem:aux`, `lem:smirnov`), Beckmann–optimization equivalence (`thm:equiv_opt`, `lem:pim`) |
| §§3.3–3.4 | [`Beckmann.lean`](Papers/arxiv_2503_21039/Beckmann.lean) | Affine KKT (`lem:4`), long-term, eikonal, capacity, and sink-graph problems (`eq:long_term`, `eq:eikonal`, `eq:capacity`, `G^ω`), Pontryagin/Wardrop link (`lem:pontryagin`, `cor:beckeq_to_wareq`), inner/pair diameters and finite propagation (`cor:4`, `rmk:1`, `thm:fin_prop`, `cor:fin_prop`) |
| §3.5 | [`Symmetrization.lean`](Papers/arxiv_2503_21039/Symmetrization.lean) | Oddness over `{i > 0}`, symmetrized graph & weights (`symDigraph`, `symWeight`, `symWeightRepaired`), nonnegative loop condition, discrete Poincaré lemma (`lem:7`), 1-Lipschitz estimate (`lem:222`), multiplier existence (`cor:ext`) |
| §3.6 | [`Elliptic.lean`](Papers/arxiv_2503_21039/Elliptic.lean) | Fenchel–Moreau duality and constitutive relation (`lem:cons_rel`), interior `C^1` regularity, elliptic characterization (`eq:ellip`), local separable potentials, `p`/`∞`/`1`-Laplacians, very degenerate, non-local, and quadratic non-local models (§§3.6.1–3.6.6) |
| §§4.1–4.2 | [`TimeExtended.lean`](Papers/arxiv_2503_21039/TimeExtended.lean) | Time-extended digraph `G^T`, `Γ^T`, `M^T(S)`, projection `π^T` (`cor:ext_gamma`, `cor:ext_gamma2`), deposit digraph `G^{T,ω}`, walk/profile deposit lifts (`thm:ext2`) |
| §§4.1, 4.3 | [`DynamicKKT.lean`](Papers/arxiv_2503_21039/DynamicKKT.lean) | Time-separable potentials `H^T`, dynamic long-term and minimal-time MFG KKT (`eq:main_long`, `eq:long_term1`, `eq:min_time_mfg`), deposit KKT (`thm:main`), piecewise-constant terminal multiplier property (`constitutive_deposit_const_on_pos`) |
| §4.4 | [`DynamicFiniteProp.lean`](Papers/arxiv_2503_21039/DynamicFiniteProp.lean) | Dynamic finite propagation (`thm:fin_prop2`) and zero-extension criteria (`thm:dyn_ext`, `cor:5`) |
| §§5.1–5.1.1 | [`OneRoad.lean`](Papers/arxiv_2503_21039/OneRoad.lean) | One-road graph reduction, obstacle problem equivalence (`lem:obs`), monotonicity (`lem:obs2`), obstacle equation–constitutive relation equivalence (`lem:obs3`) and zero-extension criterion |
| §5.1.2 | [`OneRoadQuadratic.lean`](Papers/arxiv_2503_21039/OneRoadQuadratic.lean) | Quadratic one-road free solution `J_T` (`eq:J`), finite-propagation cutoff time `T₀(β, ε)` (`lem:6`), explicit obstacle solution, comparison and antitonicity, inverse auxiliary function `f_β` |
| §5.1.2 | [`OneRoadBridge.lean`](Papers/arxiv_2503_21039/OneRoadBridge.lean) | Scaling identity, `C^1`/convexity/monotonicity of `oneRoadQuadPot`, Beckmann minimizer characterization via `quadObstacleSol`, existence and uniqueness of efficient Wardrop equilibrium edge flows |
| §5.2.1 | [`TwoRoadsLocal.lean`](Papers/arxiv_2503_21039/TwoRoadsLocal.lean) | Two-road local quadratic box minimization (`lem:2roads`), center/critical-point symmetries, unique minimizer for `γ ∈ [0, 1) ∪ (1, ∞)`, exceptional cases `ℓ₁ = ℓ₂`, `ε = 0`, `γ = 1` |
| §5.2 | [`TwoRoads.lean`](Papers/arxiv_2503_21039/TwoRoads.lean) | Two-road digraph, divergence reduction (`eq:opt_2roads`), half-integer multipliers and KKT (`eq:eq_2roads`), quadratic potential, convexity vs. strict convexity characterization (`|γ| < 1`), literal `eq:eq_2roads2` counterexample |
| §5.2 | [`TwoRoadsBridge.lean`](Papers/arxiv_2503_21039/TwoRoadsBridge.lean) | Repaired quadratic KKT equivalence (`eq:eq_2roads2`), unique minimizer for `|γ| < 1`, coordinate-wise optimality, efficient Wardrop equilibrium construction, `alg:2roads` coordinate update descent and `γ > 1` boundary complementarity |
| §§5.1–5.2, 6 | [`Appendix.lean`](Papers/arxiv_2503_21039/Appendix.lean) | Discrete 1D differences (`diffBack`, `diffFwd`, `laplacian1D`), telescoping & IBP on `{0, ..., T}`, discrete weak, strong, and comparison maximum principles (`lem:mp`) |

## Explicit Standing Conventions in the Formalization

* **Multiplicity-weighted edge flow (§2.2)**: `edgeFlow q e = ∑' w, w.edgeCount e * q w` counts edge multiplicities along non-simple walks, matching the multiplicity convention stated for `L_ξ` (`main.tex` line 139); `HasFiniteFlow q` guards infinite path sums against Lean's `0`-default on non-summable `tsum`.
* **Positive finite weights in dynamic programming (§2.1)**: `eq_edistWeight_of_dp` requires `0 < ξ e` on finite `V` (ruling out zero-weight cycles) and `isGeodesic_iff_pontryagin_dp` requires `ξ e ≠ ⊤`.
* **Interior regularity and monotonicity in §3.6**: `elliptic_beckmann_unique_minimizer` carries the standing `0 ≤ gradWithin H` condition inherited from `thm:equiv_opt` (`beckmann_equiv_opt`).
* **Finite-graph diameter bound in `cor:fin_prop` (§3.4)**: `finite_propagation_beckmann` and `finite_propagation_beckmann_card` prove `cor:fin_prop` unconditionally on every finite digraph without assuming `f⁺, f⁻ ∈ 𝒫(N)` (applying `thm:fin_prop` on unit-mass subsets and the graph cardinality bound `Fintype.card V` in general).

## Verification

Top-level umbrella module: [`Papers/arxiv_2503_21039.lean`](Papers/arxiv_2503_21039/) (`'Papers.arxiv_2503_21039'`).
