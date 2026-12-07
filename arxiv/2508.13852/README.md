# Codimension Two Spacelike Submanifolds into Null Hypersurfaces of Generalized Robertson-Walker Spacetimes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Luis J. Alías, Josué Meléndez, Matías Navarro, and Didier A. Solis**, *"Codimension two spacelike submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes"* (`arXiv:2508.13852v1`).

## Formalization Notes

- **Authors**: Luis J. Alías, Josué Meléndez, Matías Navarro, and Didier A. Solis
- **Title**: *Codimension two spacelike submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*
- **Source Version**: `arXiv:2508.13852v1` (`Alias_Melendez_Navarro_Solis_14_agosto_black.tex`)

All discrepancies documented below are minor, repairable hypothesis omissions whose intended statements and proofs are clear from the surrounding text. For each item, the literal statement in `arXiv:2508.13852v1` is accompanied by an explicit counterexample witness and disproof theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with machine-checked proofs of the sharp amended statements.

---

### 1. Theorem 4.6 (`Alias_Melendez_Navarro_Solis_14_agosto_black.tex:754–792`, `arXiv:2508.13852v1`)

#### Statement in the Preprint

Theorem 4.6 assumes that $\psi : \Sigma^n \to \Lambda^+ \subset \mathbb{L}^{n+2}$ is a codimension-two complete spacelike submanifold such that there exists *some* non-vanishing spacelike coordinate function $w = \psi_i = \langle \psi, \mathbf{e}_i \rangle$ with $2 \le i \le n + 2$ satisfying $0 < \psi_i(p) \le C r(p) \log r(p)$ for $r(p) \gg 1$. It then concludes without an ambient coordinate-swap isometry that $\psi = \psi_f \circ \Psi$, where $\psi_f : \mathbb{H}^n \to \Lambda^+ \subset \mathbb{L}^{n+2}$ is the fixed last-coordinate graph embedding $\psi_f(p) = (f(p)p, f(p))$ with $f : \mathbb{H}^n \to (0, +\infty)$.

The proof immediately begins (`Alias_Melendez_Navarro_Solis_14_agosto_black.tex:794`): *"Assume, without loss of generality, that $w = \psi_{n+2} > 0$."*

#### Counterexample for $2 \le i < n + 2$ and Adjusted formulations

Because $\psi_f(p) = (f(p)p, f(p))$ has $(n+2)$-th coordinate identically equal to $f(p) > 0$, any immersion factoring literally as $\psi_f \circ \Psi$ must have strictly positive $(n+2)$-th coordinate $\psi_{n+2} > 0$. When $2 \le i < n + 2$, positivity of $\psi_i$ does not force $\psi_{n+2} > 0$: for $n = 2$ and $i = 2$, the isometric embedding $\psi : \mathbb{H}^2 \to \Lambda^+ \subset \mathbb{L}^4$ given by $\psi(p_1, p_2, p_3) = (p_1, 1, p_2, p_3)$ has constant coordinate $\psi_2 \equiv 1$ (satisfying $0 < \psi_2 \le C r \log r$ for $r \ge 2$), while at $p = (\sqrt{2}, 0, -1) \in \mathbb{H}^2$ its fourth coordinate is $\psi_4(p) = -1 < 0$.

- **Counterexample witness and literal disproof (standard Lean axioms)**:
  - `Papers.arxiv_2508_13852.thm_4_6_counterexample_witness` (`Papers/arxiv_2508_13852/LightConeConformal.lean`)
  - `Papers.arxiv_2508_13852.thm_4_6_literal_false` (`Papers/arxiv_2508_13852/LightConeConformal.lean`)
- **Sharp amended theorems**:
  - `Papers.arxiv_2508_13852.thm_4_6_of_last`: literal factorization $\psi = \psi_f \circ \Psi$ when $w = \psi_{n+2}$ ($i = n + 2$).
  - `Papers.arxiv_2508_13852.thm_4_6_up_to_isometry`: for any $2 \le i \le n + 2$, $\iota_i \circ \psi = \psi_f \circ \Psi$ where $\iota_i : \mathbb{L}^{n+2} \to \mathbb{L}^{n+2}$ is the spatial coordinate-swap Lorentzian isometry exchanging coordinates $i$ and $n + 2$ (preserving $\Lambda^+$), and $\psi$ is a topological embedding.

---

### 2. Proposition 6.6, Theorem 6.11, and Theorem 6.12 at $n = 1$ (`Alias_Melendez_Navarro_Solis_14_agosto_black.tex:1376–1391`, `1510–1541`, `1558–1592`, `arXiv:2508.13852v1`)

#### Statements in the Preprint

In Section 5, Theorem 5.1 (`Alias_Melendez_Navarro_Solis_14_agosto_black.tex:997`) explicitly specifies $n \ge 3$ so that the spherical factor $\mathbb{S}^{n-1}$ is simply connected when upgrading a covering map to a global diffeomorphism. In Section 6.2, the analogous global results projecting to $\mathbb{S}^n$ — Proposition 6.6 (`\label{prop:luisA6}`, `L1376–1391`), Theorem 6.11 (`\label{thm:luisA7}`, `L1510–1541`), and Theorem 6.12 (`L1558–1592`) — omit the hypothesis $n \ge 2$. Their proofs (`L1401`, `L1410`, `L1417`) conclude that the covering map $\Psi : \Sigma^n \to \mathbb{S}^n$ is a global diffeomorphism, which requires simple connectivity of $\mathbb{S}^n$ ($n \ge 2$).

#### Counterexamples at $n = 1$ and Adjusted formulations

When $n = 1$, $\mathbb{S}^1$ has fundamental group $\mathbb{Z}$, and the conclusions of Proposition 6.6(a)–(c), Theorem 6.11, and Theorem 6.12 fail:

1. **Proposition 6.6(a), (b), and (c) (`L1376–1391`)**: Along the constant-$u_0$ circular cross-sections of $\Lambda_\alpha^+ \subset \mathbb{S}_1^3$, the universal-cover immersions $\psi(t) = (u_0, R(u_0)\cos(t/r_0), R(u_0)\sin(t/r_0), \alpha + \sqrt{1-\alpha^2} u_0)$ with $r_0 = |R(u_0)| > 0$ are complete, connected, spacelike isometric immersions of $\Sigma^1 = \mathbb{R}$ into $\Lambda_0^+$ (part (a)), $\Lambda_{\alpha,-}^+$ (part (b)), and $\Lambda_{\alpha,+}^+$ with bounded coordinate $u \equiv u_0 \le C r \log r$ (part (c)), even though $\Sigma^1 = \mathbb{R}$ is neither compact nor diffeomorphic to $\mathbb{S}^1$.
   - **Counterexample witnesses and literal disproofs (standard Lean axioms)**:
     - `Papers.arxiv_2508_13852.prop_6_6_a_counterexample_witness` and `Papers.arxiv_2508_13852.prop_6_6_a_literal_false` (`Papers/arxiv_2508_13852/DeSitterNullconesErrata.lean`)
     - `Papers.arxiv_2508_13852.prop_6_6_b_counterexample_witness` and `Papers.arxiv_2508_13852.prop_6_6_b_literal_false` (`Papers/arxiv_2508_13852/DeSitterNullconesErrata.lean`)
     - `Papers.arxiv_2508_13852.prop_6_6_c_counterexample_witness` and `Papers.arxiv_2508_13852.prop_6_6_c_literal_false` (`Papers/arxiv_2508_13852/DeSitterNullconesErrata.lean`)
2. **Theorem 6.11 (`\label{thm:luisA7}`, `L1510–1541`) and Theorem 6.12 (`L1558–1592`)**: Equipping $\mathbb{S}^1$ with the round metric of radius $2 |R(u_0)|$ and composing the canonical cross-section with the smooth $2$-to-$1$ squaring map $(x_0, x_1) \mapsto (x_0^2 - x_1^2, 2 x_0 x_1)$ yields a compact, connected, spacelike isometric immersion into $\Lambda_0^+$ (Theorem 6.11) and into $\Lambda_{\alpha,-}^+$ or $\Lambda_{\alpha,+}^+$ (Theorem 6.12) that is $2$-to-$1$, hence neither a topological embedding nor globally factorizable as $\psi_{f,\alpha} \circ \Psi$ for any diffeomorphism $\Psi : \Sigma^1 \to \mathbb{S}^1$.
   - **Counterexample witnesses and literal disproofs (standard Lean axioms)**:
     - `Papers.arxiv_2508_13852.thm_6_11_counterexample_witness` and `Papers.arxiv_2508_13852.thm_6_11_literal_false` (`Papers/arxiv_2508_13852/DeSitterNullconesErrata.lean`)
     - `Papers.arxiv_2508_13852.thm_6_12_counterexample_witness`, `Papers.arxiv_2508_13852.thm_6_12_counterexample_pos_witness`, and `Papers.arxiv_2508_13852.thm_6_12_literal_false` (`Papers/arxiv_2508_13852/DeSitterNullconesErrata.lean`)
3. **Sharp amended theorems (`2 ≤ n`) and full-dimension Corollary 6.7 (`1 ≤ n`)**:
   - Adding $2 \le n$ restores simple connectivity of $\mathbb{S}^n$, and all parts of Proposition 6.6 (`prop_6_6_a`, `prop_6_6_b`, `prop_6_6_c`, `prop_6_6_c_of_bddAbove`, `prop_6_6_c_of_limsup` in `DeSitterNullcones.lean`), Theorem 6.11 (`thm_6_11_compact_alpha_zero_factorization` in `DeSitterSphereClassification.lean`), and Theorem 6.12 (`thm_6_12_compact_alpha_pos_factorization` in `DeSitterSphereClassification.lean`) are proved in full.
   - Note that Corollary 6.7 (`L1420–1423`) — asserting the existence of *some* conformal diffeomorphism $\Sigma^n \to \mathbb{S}^n$ for compact $\Sigma^n$ — holds even at $n = 1$ (with conformal factor $(k |R(\psi_1)|)^{-1}$ where $k \ge 1$ is the covering degree of $\Psi$), and is proved for all $1 \le n$ in `Papers.arxiv_2508_13852.cor_6_7_compact_conformal_of_one_le` (`DeSitterCompactConformalDimOne.lean`), alongside `Papers.arxiv_2508_13852.cor_6_7_compact_conformal` (`2 ≤ n`, with conformal factor $|R(\psi_1)|^{-1}$).

## Source & Attribution

- **Title**: *Codimension two spacelike submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*
- **Author(s)**: Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis
- **Copyright**: Copyright © 2025 Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13852 (`arXiv:2508.13852v1`, version `arXiv:2508.13852v1`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, construction, example, remark, lemma, proposition, theorem, and corollary in `arXiv:2508.13852v1` (Sections 2–6 and the Appendix, Section 7) is formalized in `namespace Papers.arxiv_2508_13852` and re-exported by the umbrella module `Papers/arxiv_2508_13852.lean`.

- **Axiom profile**: All declarations in this formalization hold under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorem axioms:
  - Theorem 4.11 (`Papers.arxiv_2508_13852.thm_4_11_stochastically_complete`) uses `RiemannianGeometry.isStochasticallyComplete_iff_hasWeakOmoriYauMaxPrinciple` (`PaperLib.Geometry.Riemannian.StochasticCompleteness`), formalizing the Pigola–Rigoli–Setti equivalence between heat-kernel stochastic completeness and the weak Omori–Yau maximum principle on open Riemannian manifolds, which is proved unconditionally under standard Lean axioms.
  - All other cited geometric-analysis foundations — including the Aviles–McOwen conformal completeness criterion (Lemma 4.1), the Kobayashi–Nomizu covering map theorem (Lemma 4.2), and the Ahlfors–Blanc–Fiala–Huber parabolicity theorem for complete surfaces of nonnegative Gaussian curvature (used in Theorem 4.9) — are also proved under standard Lean axioms.
- **Repaired minor hypothesis omissions**: Two repairable discrepancies in `arXiv:2508.13852v1` (omission of an ambient coordinate-swap Lorentzian isometry when $2 \le i < n + 2$ in Theorem 4.6, and omission of the dimension hypothesis $2 \le n$ needed for simple connectivity of $\mathbb{S}^n$ in Proposition 6.6, Theorem 6.11, and Theorem 6.12) are accompanied by explicit counterexample witnesses and disproofs under standard Lean axioms together with proofs of the sharp amended statements; see `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2508_13852.lean` | Umbrella module re-exporting all 19 paper modules. |
| `SpacelikeImmersion.lean` | Codimension-two spacelike isometric immersions `IsSpacelikeIsometricImmersion` and Lorentzian tangent/normal projections (`tanProj`, `tanPart`, `norPart`). |
| `GRWNullcone.lean` | §2.1 GRW future nullcones `grwFutureNullcone`, conformal time, potential `nullconePotential`, null generator `halfGradNullcone` (`eq:gradF`, `eq:null_lambda`), and Example 2.1 (`ex:L`). |
| `LorentzMinkowski.lean` | Flat Lorentz-Minkowski metric `minkowskiMetric` on `ℝ × E` and future light cone `futureLightCone`. |
| `NullFrame.lean` | §2.2 Canonical normal null frame `{ξ, η}` (`grwNullXi`, `grwNullEta`), Proposition 2.2 (`prop_null_frame`), and Corollary 2.3 (`coro_prop_null_frame`). |
| `GaussWeingarten.lean` | §3 Gauss and Weingarten formulas (`eq:Gauss_luis`, `eq:Wein_luis`), `secondFundForm`, `shapeOp`, `normalConn`, `nullExpansion`, and `meanCurvatureVec`. |
| `ShapeOperators.lean` | §2.2 Ambient Levi-Civita derivative identities (`eq:nablaxi`, `eq:U`, `eq:luis1`). |
| `ShapeOperatorsModel.lean` | §3 Shape operators and normal connection for constant-curvature fibers: Lemma 3.1 (`lem:shape`), Proposition 3.2 (`prop:shapeoperators_product`), and Corollary 3.3 (`coro:prop:shapeoperators`). |
| `ShapeOperatorsEuclidean.lean` | §3 Euclidean-fiber specialization (`eq:luis4`, `eq:luis3`, `eq:luis2`) and Proposition 3.4 (`prop:shapeoperators`). |
| `ConformalCurvature.lean` | §7 Appendix conformal sectional and scalar curvature formulas: Lemma 7.1 (`lem:conformal`), Remark 7.2 (`eq:gauss_conformal`), and Minkowski Gauss scalar-curvature relation. |
| `LightConeConformal.lean` | §4.1 Hyperbolic conformal projection in `Λ⁺ ⊂ L^{n+2}`: Lemma 4.1 (`lem:complete`), Lemma 4.2 (`lem:coveringmap`), Theorem 4.3 (`thm:02`), Corollary 4.4, Example 4.5 (`ex:hyperbolic`), and Theorem 4.6 (`thm_4_6_of_last`, `thm_4_6_up_to_isometry`, plus `thm_4_6_counterexample_witness` and `thm_4_6_literal_false`). |
| `LightConeTrapped.lean` | §4.2 Penrose trapped/marginally trapped/weakly trapped definitions, mean curvature & causal characterizations (`eq:mcv`, `eq:mcv^2`), Corollary 4.7 (`corollary:trapped`), Remark 4.8 (`remark_scal`), Theorem 4.9, Theorem 4.10 (`thm:parab`), and Theorem 4.11. |
| `LightlikeCylinder.lean` | §5 Conformal classification in the lightlike cylinder `Λ⁺ × ℝ ⊂ L^{n+2}`: Theorem 5.1 (`thm:01`, `n ≥ 3`) and Theorem 5.4 (`n ≥ 2`). |
| `LightlikeCylinderWarped.lean` | §5 Warped product immersions `ℝ ×_f 𝕊^{n-1} → Λ⁺ × ℝ`, sharpness at `f(t) = t² + 1` (Example 5.2), and bounded-above global conformal diffeomorphism (Remark 5.3). |
| `DeSitter.lean` | §6 De Sitter spacetime `𝕊_1^{n+2}`, warped product isometry `-ℝ ×_{cosh} 𝕊^{n+1} → 𝕊_1^{n+2}` (`eq:iso:deSitter`), parallel-hypersurface null graphs, ruling parametrization, and nullcones `Λ_α⁺` (Definition 6.4). |
| `DeSitterLightCone.lean` | §6.1 Vertex light cone `Λ⁺ = Λ₁⁺ ⊂ 𝕊_1^{n+2}`: Theorem 6.1 (`hype:deSitter`), Example 6.2, and Corollary 6.3. |
| `DeSitterNullcones.lean` | §6.2 Spherical projection `Ψ : S → 𝕊ⁿ`, Theorem 6.5 (`thm:GCone`), Proposition 6.6 (`prop:luisA6` (a)–(c), `2 ≤ n`), and Corollary 6.7 (`2 ≤ n` with explicit conformal factor `R(ψ₁)⁻²`). |
| `DeSitterCompactConformalDimOne.lean` | §6.2 Alias `thm_6_5_localDiffeomorph_sphere` and full-dimension Corollary 6.7 (`cor_6_7_compact_conformal_of_one_le`, `1 ≤ n`, including `n = 1`). |
| `DeSitterSphereClassification.lean` | §6.2 Canonical embeddings `ψ_{f,α} : 𝕊ⁿ → Λ_α⁺` (Examples 6.8–6.10, `ex:luisA3`–`ex:luisA5`) and global compact factorizations for `2 ≤ n` (Theorem 6.11 `thm:luisA7` and Theorem 6.12). |
| `DeSitterNullconesErrata.lean` | §6.2 Explicit `n = 1` counterexample witnesses and literal disproofs for Proposition 6.6(a)–(c), Theorem 6.11, and Theorem 6.12. |

## Paper-to-Lean Claim Map

| Paper Item (`arXiv:2508.13852v1`) | Lean Declaration(s) in `Papers.arxiv_2508_13852` |
|:--- |:--- |
| §2.1 Eqs. `(2.1)`–`(2.2)` (`eq:gradF`, `eq:null_lambda`) | `mgradient_nullconePotential`, `grwWarpedMetric_halfGradNullcone_self`, `isNullAt_halfGradNullcone_of_mem_grwFutureNullcone` |
| Example 2.1 (`ex:L`) | `nullconePotential_euclidean_one`, `grwFutureNullcone_euclidean_one`, `halfGradNullcone_euclidean_one` |
| §2.2 Eq. `(2.3)` (`eq:toppartialt`) | `tanPart_grwUnitTimeField`, `grwUnitTimeField_decomp`, `grwWarpedMetric_norPart_grwUnitTimeField_self` |
| Proposition 2.2 (`prop:null_frame`) | `prop_null_frame`, `grwNullXi`, `grwNullEta` |
| Corollary 2.3 (`coro:prop:null_frame`) | `coro_prop_null_frame` |
| §2.2 Eqs. `(2.6)`–`(2.8)` (`eq:nablaxi`, `eq:U`, `eq:luis1`) | `leviCivitaConnection_halfGradNullcone`, `leviCivitaConnection_grwUnitTimeField_eq`, `leviCivitaConnection_halfGradNullcone_product` |
| §3 Eqs. `(3.1)`–`(3.2)` (`eq:Gauss_luis`, `eq:Wein_luis`) | `gauss_formula`, `weingarten_formula`, `meanCurvatureVec_eq_nullFrame`, `inner_meanCurvatureVec_self_eq_nullExpansion` |
| Lemma 3.1 (`lem:shape`) | `shapeOp_norPart_grwUnitTimeField`, `normalConn_norPart_grwUnitTimeField`, `nullExpansion_norPart_grwUnitTimeField` |
| Proposition 3.2 (`prop:shapeoperators_product`) | `prop_shapeoperators_product` |
| Corollary 3.3 (`coro:prop:shapeoperators`) | `coro_prop_shapeoperators` |
| Proposition 3.4 (`prop:shapeoperators`) | `prop_shapeoperators` |
| Lemma 4.1 (`lem:complete`) | `lem_complete` |
| Lemma 4.2 (`lem:coveringmap`) | `lem_coveringmap` |
| Theorem 4.3 (`thm:02`) | `thm_4_3_lightCone_conformal_hyperbolic` |
| Corollary 4.4 | `cor_4_4_noncompact` |
| Example 4.5 (`ex:hyperbolic`) | `lightConeHypMap`, `ex_4_5_lightConeHypMap`, `ex_4_5_isSpacelikeIsometricImmersion` |
| Theorem 4.6 (repaired + disproof; see `## Formalization Notes`) | `thm_4_6_of_last`, `thm_4_6_up_to_isometry`, `thm_4_6_counterexample_witness`, `thm_4_6_literal_false` |
| §4.2 Eqs. `(4.5)`–`(4.6)` (`eq:mcv`, `eq:mcv^2`) | `eq_mcv`, `eq_mcv_sq`, `isTrapped_iff_meanCurvatureVec`, `isMarginallyTrapped_iff_meanCurvatureVec`, `isWeaklyTrapped_iff_meanCurvatureVec` |
| Corollary 4.7 (`corollary:trapped`) | `corollary_trapped` |
| Remark 4.8 (`remark_scal`) | `eq_scal_u`, `remark_scal_trapped`, `remark_scal_marginallyTrapped`, `remark_scal_weaklyTrapped`, `not_weaklyTrapped_of_nonneg_scalarCurvature_ne_zero` |
| Theorem 4.9 | `thm_4_9_parabolic_surface`, `thm_4_9_complete_surface` |
| Theorem 4.10 (`thm:parab`) | `thm_4_10_parab` |
| Theorem 4.11 | `thm_4_11_stochastically_complete` |
| Theorem 5.1 (`thm:01`) | `thm_5_1_lightlikeCylinder_conformal_sphere_prod_real` |
| Example 5.2 | `ex_5_2_warpedCylinderImmersion`, `ex_5_2_conformal_of_growth`, `ex_5_2_sharpness_sq_add_one` |
| Remark 5.3 | `rem_5_3_bounded_above` |
| Theorem 5.4 | `thm_5_4_lightlikeCylinder_conformal_hyperbolic_prod_real` |
| Theorem 6.1 (`hype:deSitter`) | `thm_6_1_deSitter_lightCone_conformal_hyperbolic` |
| Example 6.2 | `deSitterHypMap`, `ex_6_2_deSitterHypMap`, `ex_6_2_isSpacelikeIsometricImmersion` |
| Corollary 6.3 | `cor_6_3_deSitter_lightCone_factorization` |
| §6.2 Warped isometry `(6.2)`, parallel null graph & Definition 6.4 | `deSitterWarpedIso`, `deSitterNullGraph_hyperplane_eq`, `deSitterRulingMap`, `deSitterLightConeAlpha` |
| Theorem 6.5 (`thm:GCone`) | `thm_6_5_localDiffeomorph_sphere` (`thm_6_4_localDiffeomorph_sphere`) |
| Proposition 6.6 (`prop:luisA6`, `2 ≤ n` + `n = 1` disproofs) | `prop_6_6_a`, `prop_6_6_b`, `prop_6_6_c`, `prop_6_6_c_of_bddAbove`, `prop_6_6_c_of_limsup`, `prop_6_6_a_literal_false`, `prop_6_6_b_literal_false`, `prop_6_6_c_literal_false` |
| Corollary 6.7 (`1 ≤ n` and `2 ≤ n`) | `cor_6_7_compact_conformal_of_one_le`, `cor_6_7_compact_conformal` |
| Examples 6.8, 6.9, 6.10 (`ex:luisA3`–`ex:luisA5`) | `ex_6_8_alpha_zero_one`, `ex_6_9_alpha_neg`, `ex_6_9_isSpacelikeIsometricImmersion`, `ex_6_10_alpha_pos`, `ex_6_10_isSpacelikeIsometricImmersion` |
| Theorem 6.11 (`thm:luisA7`, `2 ≤ n` + `n = 1` disproof) | `thm_6_11_compact_alpha_zero_factorization`, `thm_6_11_counterexample_witness`, `thm_6_11_literal_false` |
| Theorem 6.12 (`2 ≤ n` + `n = 1` disproof) | `thm_6_12_compact_alpha_pos_factorization`, `thm_6_12_counterexample_witness`, `thm_6_12_counterexample_pos_witness`, `thm_6_12_literal_false` |
| Lemma 7.1 (`lem:conformal`) | `lem_conformal_sectionalCurvature`, `lem_conformal_scalarCurvature` |
| Remark 7.2 (`eq:gauss_conformal`) | `remark_conformal_finrank_two`, `remark_conformal_scalarCurvature_finrank_two` |
