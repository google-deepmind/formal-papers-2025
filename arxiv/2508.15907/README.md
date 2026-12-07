# Uniform-in-Temperature Locality Estimates for Weakly Interacting Quantum Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arka Adhikari, Joscha Henheik, Marius Lemm, and Tom Wessel,
*Uniform-in-temperature locality estimates for weakly interacting quantum systems*
(`arXiv:2508.15907v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no additional axioms or external postulates.

## Formalization Notes

None.

*Formalization notes (standard conventions and proof refinements; not mathematical discrepancies in
the compiled theorem statements of `arXiv:2508.15907v2`):*

- In `thm:LI` (`sec:mainres`, line 563), the support `Y` of the local observable `B` is taken to
  satisfy `Y ⊆ Λ'` (matching the hypothesis `Y ⊂ Λ'` stated in `thm:LI_swap`, line 1711, and in
  the introduction, line 172, so that `B ∈ 𝒜_Y` embeds into both `𝒜_{Λ'}` and `𝒜_Λ`).
- In the proof of `thm:LI` (`sec:proof-LI`, lines 1735–1866), replacing the interior-containment
  event `E(Y, (Λ')°)` of `thm:LI_swap` with the slightly weaker boundary-disjointness event
  `E'(Y, Λ° \ (Λ')°)` (that the supercluster of `Y` avoids `Λ° \ (Λ')°`) yields the exact
  `dist(Y, Λ \ Λ')` exponent directly even when `Y` touches `Λ' \ (Λ')°`. Both `thm_LI_swap`
  (verbatim `E(Y, (Λ')°)`) and `thm_LI_swap_boundary` (`E'(Y, Λ° \ (Λ')°)`) are proved in
  `Papers/arxiv_2508_15907/LocalIndistinguishability.lean`.
- In `ex:XXZ` (`eq:XXZ`, line 357), the finite-range condition `J_{12}(x, y) = J_3(x, y) = 0` for
  `d(x, y) ≥ R` is a special case of support within `B_R(x)` (`d(x, y) ≤ R`), and decomposing
  off-site hopping pairs `σ⁺_x σ⁻_y + σ⁻_x σ⁺_y` uses `J_{12}(x, x) = 0` (since diagonal terms
  `x = y` contribute only scalar multiples of the identity); `XXZExample.lean` formalizes the
  general finite-range `d(x, y) ≤ R` disordered XXZ model.

## Source & Attribution

- **Title**: *Uniform-in-temperature locality estimates for weakly interacting quantum systems*
- **Author(s)**: Arka Adhikari, Joscha Henheik, Marius Lemm, Tom Wessel
- **Copyright**: Copyright © 2026 Arka Adhikari, Joscha Henheik, Marius Lemm, Tom Wessel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.15907 (`arXiv:2508.15907v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All formalizable definitions, lemmas, theorems, corollaries, and examples from `arXiv:2508.15907v2`
are formalized under standard Lean axioms on canonical `TauCeti.QuantumSpin` local matrix algebras
and the quasi-local $C^*$-algebra `CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)`:

- **Uniform-in-temperature decay of correlations (`thm:DoC`)**: proved for all spatial dimensions
  `D`, local Hilbert space dimensions `q ≥ 1` (`[NeZero q]`), interaction ranges `R`, inverse
  temperatures `β ≥ 0`, finite volumes `Λ ⊂ ℤ^D`, and $R$-connected supports `X, Y ⊆ Λ`, with
  explicit constants `a, C₁, C₂, ξ` independent of `Λ`, `β`, and uniform norm bounds `C_int`
  (note that `thm:DoC`, `thm:LI`, and `thm:LPPL` do not even require the uniform operator-norm
  bound `‖h_x‖, ‖v_x‖ ≤ C_int`, which is only needed for existence of the infinite-volume dynamics
  in Corollary (i) and (iv)).
- **Uniform-in-temperature local indistinguishability (`thm:LI`)**: proved via both the verbatim
  interior swapping theorem (`thm:LI_swap`) and the sharper boundary swap excluding
  `Λ° \ (Λ')°`, giving exponential decay directly in `dist(Y, Λ \ Λ')`.
- **Thermodynamic limit & KMS property (Corollary (i)–(iv))**: constructed directly on
  `CStarAlgebra.QuasiLocalSpinAlgebra (Lattice D) (Fin q)` using the Hadamard commutator series
  and compactness group-extension for `τ_t^{ℤ^D}`, Cauchy-net convergence of lifted finite-volume
  Gibbs states to `ω_{ℤ^D}^β` satisfying LI and DoC with the exact same constants, and
  stability of KMS states under strong convergence of one-parameter $C^*$-actions.
- **Local perturbations perturb locally (`thm:LPPL`)**: proved via perturbed cluster operators
  `\tilde{T}_{I_1}^{I_2}`, perturbed cluster splitting (`lem:LPPL-split-two-clusters`), the
  perturbed swapping theorem, and perturbed partition-function monotonicity.
- **Disordered XXZ witness (`ex:XXZ`)**: formalizes the disordered XXZ Hamiltonian on `ℂ^2` with
  finite-range Hermitian couplings, verifies non-commutativity (`H^0 V ≠ V H^0`) on a concrete 1D
  chain, and jointly instantiates all hypotheses and conclusions of `thm:DoC`, `thm:LI`, and
  `thm:LPPL`.

## Section-to-Module Map

| Source section / item (`arXiv:2508.15907v2`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| §2.1 `sec:setup`, `def:connected-sets-setup`, `def:connected-to-each-other`, `def:connected-sets` | `Papers/arxiv_2508_15907/LatticeGeometry.lean` | `Lattice`, `l1Dist`, `setDist`, `latticeBall`, `regionInterior`, `regionClosure`, `IsRConnectedPair`, `IsRConnectedSets`, `rConnGraph`, `IsRConnected` |
| §2.1 `sec:setup`, `eq:relative-boundedness-assumption`, `eq:partition-function`, `eq:Gibbs-state` | `Papers/arxiv_2508_15907/Defs.lean` | `LocalAlg`, `siteOp`, `H0`, `V`, `H`, `Z0`, `Z`, `gibbsExp`, `toInteraction`, `IsGappedOnSite`, `IsRelFormBounded` |
| §3.2–3.3, §4.1 cluster operators & trace factorization | `Papers/arxiv_2508_15907/ClusterOperators.lean` | `T_op`, `T_tilde_op`, `T_op_factor_H0`, `T_op_union_of_disjoint`, `trace_inclusion_mul_inclusion_of_disjoint`, `Z0_union_of_disjoint`, `one_le_re_Z0`, `Z0_tilde`, `Z_tilde`, `gibbsExp_tilde` |
| §2.1, §3.6 WLOG `v_x ≤ 0` shift & truncated shift | `Papers/arxiv_2508_15907/WlogShift.lean` | `shiftedH`, `shiftedV`, `shiftedVTrunc`, `H_shifted_eq`, `H_shiftedTrunc_eq`, `neg_shiftedV_posSemidef`, `isRelFormBounded_shiftedV` |
| §3.2 `lem:TInorm`, §3.5 trace bounds, §4.1 `lem:LPPL-TInorm` | `Papers/arxiv_2508_15907/AnalyticBound.lean` | `inclusion_exclusion_finset`, `polydisk_schwarz_bound`, `norm_T_op_le`, `norm_T_tilde_op_le`, `norm_trace_mul_T_op_div_Z0_le`, `norm_trace_mul_T_tilde_op_div_Z0_tilde_le` |
| §3.3 `def:confsuppweight`, `lem:split-two-clusters`, `defn:supercluster`, `thm:sum-over-superclusters-with-A-B-in-different-clusters-vanish`, `lem:superclust` | `Papers/arxiv_2508_15907/ClusterExpansion.lean` | `obsConfigWeight`, `configWeight`, `lem_split_two_clusters`, `superclusters`, `InSameSupercluster`, `thm_supercluster_swap_cancel`, `lem_superclust_two`, `lem_superclust_first`, `lem_superclust_second` |
| §3.4 `lem:ratiopartition`, §3.5 `lem:counting`, §4.1 perturbed ratio | `Papers/arxiv_2508_15907/PartitionAndCounting.lean` | `lem_ratiopartition`, `lem_ratiopartition_perturbed`, `lem_counting`, `inner_sum_interior_union_cover_le`, `sum_rConn_clusters_pow_le` |
| §2.2, §3.5 `thm:DoC`, `eq:thm-DoC` | `Papers/arxiv_2508_15907/DecayOfCorrelations.lean` | `thm_DoC_explicit`, `thm_DoC` |
| §2.2, §3.6 `thm:LI_swap`, `thm:LI`, `eq:thm-LI` | `Papers/arxiv_2508_15907/LocalIndistinguishability.lean` | `thm_LI_swap`, `thm_LI_swap_boundary`, `thm_LI_explicit`, `thm_LI` |
| §4 `thm:LPPL`, `lem:LPPL-split-two-clusters`, LPPL swap | `Papers/arxiv_2508_15907/LPPL.lean` | `lem_LPPL_split_two_clusters`, `thm_LPPL_swap_cancel`, `thm_LPPL_explicit`, `thm_LPPL` |
| §2.2 Corollary (i) infinite-volume dynamics | `Papers/arxiv_2508_15907/FiniteRangeDynamics.lean` | `finiteVolumeAction`, `hasSum_hadamard_exp`, `uniformCauchySeqOn_finiteVolumeAction`, `infiniteVolumeAction`, `tendsto_finiteVolumeAction_atTop` |
| §2.2 Corollary (i)–(iv) thermodynamic limit & KMS | `Papers/arxiv_2508_15907/ThermodynamicLimit.lean` | `thermodynamicLimitState`, `thermodynamicLimitState_LI`, `thermodynamicLimitState_DoC`, `isKMSState_thermodynamicLimitState`, `cor_thermodynamic_limit` |
| §1.2 `ex:XXZ`, `eq:XXZ` disordered XXZ example | `Papers/arxiv_2508_15907/XXZExample.lean` | `xxzOnSite`, `xxzBallTerm`, `isGappedOnSite_xxzOnSite`, `isRelFormBounded_xxz`, `xxzChain_H0_mul_V_ne`, `xxz_nonvacuity_witness`, `xxz_satisfies_DoC_LI_LPPL` |

Supporting reusable $C^*$-algebra results used by the thermodynamic limit live in
`PaperLib/Analysis/CStarAlgebra/QuasiLocalSpinExt.lean` and
`PaperLib/Analysis/CStarAlgebra/KMSLimit.lean`.
