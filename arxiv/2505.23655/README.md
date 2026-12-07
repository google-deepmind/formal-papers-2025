# Keyed Chaotic Dynamics for Privacy-Preserving Neural Inference (`arXiv:2505.23655`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical constructions, equations, algorithm, and dynamical and
information-theoretic properties presented in Peter David Fagan, *Keyed Chaotic Dynamics for
Privacy-Preserving Neural Inference* (`arXiv:2505.23655`), verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Keyed Chaotic Dynamics for Privacy-Preserving Neural Inference*
- **Author(s)**: Peter David Fagan
- **Copyright**: Copyright © 2025 Peter David Fagan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.23655 (`arXiv:2505.23655`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source preprint (`main.tex`, 435 lines) is a conceptual
proposal introducing keyed chaotic graph dynamical systems for real-valued tensor masking during
neural inference. It contains no numbered theorem, lemma, proposition, or corollary environments
and explicitly defers formal adversarial analysis and empirical evaluation to future work.

This package faithfully formalizes every mathematical definition, equation, candidate chaotic
map, diagnostic formula, and algorithmic procedure in Sections 3–5—Equations (1)–(4), Table 1,
the Section 3.2.3 two-trajectory Lyapunov exponent estimator, Algorithm 1, and Section 4.1
authenticated inference—together with rigorous theorems establishing their algebraic, dynamical,
and secrecy properties under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Modules and Upstream Reuse

| Module | Contents | Key upstream declarations reused |
| :--- | :--- | :--- |
| `Papers.arxiv_2505_23655.Defs` | Eq. (1) subkey derivation, Eq. (2) Hadamard weight masking, Table 1 maps, Eqs. (3)–(4) diffusive coupling, §3.2.3 Lyapunov estimator, Algorithm 1 (`KeyedGraphDynamics`, `toEncScheme`) | `Mathlib.Combinatorics.SimpleGraph.AdjMatrix`, `Matrix.hadamard`, `EuclideanSpace`, `Int.fract`, `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` |
| `Papers.arxiv_2505_23655.ChaoticDynamics` | Graph coupling properties, Laplacian representation, synchronization invariance, symmetric sum conservation, convex interval preservation, logistic–tent semi-conjugacy, Table 1 Baker's map contraction, standard map `mod 2π` reduction & bijectivity, Arnold's cat map conjugacy/bijectivity/positive Lyapunov exponent, Lyapunov estimator bounds & exact recovery | `TauCeti.catMap`, `TauCeti.catMap_def`, `TauCeti.det_catMap` |
| `Papers.arxiv_2505_23655.Encryption` | Eq. (1) domain separation and key-length boundary analysis, Algorithm 1 & §4.1 round-trip correctness, bijectivity, wrong-key residual, affine translation & nonce-reuse recovery, impossibility of `PerfectlySecret`/`CiphertextIndist` over continuous `ℝ` tensors with finite keys, finite-group positive secrecy contrast, non-degenerate `2 × 2` witness | `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.CiphertextIndist`, `EncScheme.PerfectlySecret`, `EncScheme.perfectlySecret_iff_ciphertextIndist`, `Cslib.Probability.PMF.uniformOfFintype`, `uniformOfFintype_map_equiv` |
| `Papers.arxiv_2505_23655` | Root re-export umbrella | — |

## Source-to-Lean Correspondence

| Source reference (`main.tex`) | Lean declarations (`Papers.arxiv_2505_23655.*`) |
| :--- | :--- |
| §3.1 Eq. (1) (`main.tex:121-127`) & Alg. 1 (`main.tex:254-257`) | `SubkeyDomain`, `subkeyInput`, `deriveSubkey`, `subkeyInput_injective_domain`, `deriveSubkey_ne_of_ne`, `subkeyInput_injective_of_same_key_size`, `subkeyInput_collision_of_varying_key_size` |
| §3.2.1 Eq. (2) (`main.tex:147-149`) | `coupledWeightMatrix`, `coupledWeightMatrix_apply`, `coupledWeightMatrix_diag`, `coupledWeightMatrix_bot`, `coupledWeightMatrix_isSymm`, `coupledWeightMatrix_nonneg` |
| §3.2.2 Eqs. (3)–(4) (`main.tex:158-160, 227-229`) | `localUpdate`, `diffusiveCouplingTerm`, `diffusiveUpdate`, `weightedLaplacian`, `diffusiveUpdate_eq_local_add_coupling`, `diffusiveUpdate_eq_one_sub_laplacian_mulVec`, `diffusiveUpdate_const`, `diffusiveUpdate_iterate_const`, `sum_diffusiveUpdate_eq_of_isSymm`, `diffusiveUpdate_mem_Icc`, `diffusiveUpdate_mem_Ioo`, `diffusiveUpdate_iterate_mem_Icc` |
| §3.2.2 Table 1: Logistic & Tent maps (`main.tex:173-183`) | `logisticMap`, `tentMap`, `logisticMap_mem_Icc`, `logisticMap_mem_Ioo`, `logisticMap_four_half`, `tentMap_mem_Icc`, `tentMap_at_peak`, `tentMap_half_dist_eq_two_mul`, `logisticMap_four_semiconj_tentMap_half`, `logisticMap_four_iterate_semiconj_tentMap_half` |
| §3.2.2 Table 1: Baker's map (`main.tex:185-193`) | `tableBakerMap`, `tableBakerMap_iterate_left`, `tableBakerMap_iterate_right`, `tableBakerMap_left_contraction` |
| §3.2.2 Table 1: Standard map (`main.tex:195-200`) | `modTwoPi`, `standardMapLift`, `standardMap`, `modTwoPi_mem_Ico`, `modTwoPi_add_int_mul`, `standardMap_eq_modTwoPi_lift`, `standardMapLift_bijective` |
| §3.2.2 Table 1: Arnold's cat map (`main.tex:202-219`) | `arnoldCatMatrix`, `arnoldCatMap`, `arnoldCatMapInv`, `swap_mul_arnoldCatMatrix_mul_swap`, `det_arnoldCatMatrix`, `trace_arnoldCatMatrix`, `arnoldCatMap_mem_unitSquare`, `arnoldCatMap_leftInvOn`, `arnoldCatMap_rightInvOn`, `arnoldCatMatrix_unstable_eigenvector` |
| §3.2.3 Lyapunov diagnostic (`main.tex:236-244`) | `renormalizePerturbed`, `twoTrajectoryPair`, `trajectorySeparation`, `lyapunovEstimate`, `norm_renormalizePerturbed_sub_lt`, `norm_renormalizePerturbed_sub_eq`, `lyapunovEstimate_smul_eq_log`, `lyapunovEstimate_smul_pos_iff` |
| §3.3 Alg. 1 & §4.1 Authenticated inference (`main.tex:250-275, 312-330`) | `KeyedGraphDynamics`, `KeyedGraphDynamics.couplingMatrix`, `stateAt`, `generateMask`, `encrypt`, `decrypt`, `toEncScheme`, `encrypt_decrypt_roundtrip`, `decrypt_encrypt_roundtrip`, `encrypt_bijective`, `authenticated_inference_roundtrip`, `decrypt_encrypt_wrong_key`, `decrypt_encrypt_eq_self_iff` |
| §5.2–5.3 Security properties & limitations (`main.tex:358-385`) | `encrypt_sub_encrypt`, `recover_mask_from_known_plaintext`, `nonce_reuse_plaintext_recovery`, `not_ciphertextIndist_toEncScheme`, `not_perfectlySecret_toEncScheme`, `finiteAdditiveMaskScheme`, `finiteAdditiveMaskScheme_perfectlySecret`, `demoKeyedSystem_witness` |

## Formalization Notes

1. **Table 1 Baker's map formula (`main.tex:185-193`, `arXiv:2505.23655`).** Table 1 prints the
   Baker's map update as $(x_{i+1}, y_{i+1}) = (s x_i, y_i)$ for $x_i < s$ and
   $((1 - s) x_i + s, (1 - s) y_i + s)$ for $x_i \ge s$, omitting the horizontal stretching
   factors $1/s$ and $1/(1 - s)$ of the standard Baker's map. Formalizing the printed formula
   verbatim (`tableBakerMap`), we prove in `tableBakerMap_iterate_left`,
   `tableBakerMap_iterate_right`, and `tableBakerMap_left_contraction` that for every
   $s \in (0, 1)$, both $[0, s)$ and $[s, 1]$ are forward-invariant and trajectories contract
   exponentially at rates $s^t$ and $(1 - s)^t$ rather than exhibiting chaotic divergence.
2. **Table 1 state intervals for the logistic and tent maps (`main.tex:173-183`).** Table 1
   annotates both the logistic and tent maps with $x_i \in (0, 1)$. For the logistic map,
   $(0, 1)$ is strictly preserved for $0 < r < 4$ (`logisticMap_mem_Ioo`), while at the
   fully chaotic parameter $r = 4$ the midpoint satisfies $4 \cdot \tfrac{1}{2}(1 - \tfrac{1}{2}) = 1$
   (`logisticMap_four_half`). Likewise, for the tent map with $0 < \mu < 1$, the point
   $x = \mu \in (0, 1)$ maps to $1$ (`tentMap_at_peak`). Both maps preserve the closed
   interval $[0, 1]$ (`logisticMap_mem_Icc`, `tentMap_mem_Icc`).
3. **Subkey concatenation boundary in Eq. (1) (`main.tex:121-127`, `main.tex:254-257`).**
   Because the four ASCII domain labels `"graph"`, `"params"`, `"init"`, and `"noise"` have
   pairwise distinct leading bytes, cross-domain separation holds unconditionally across all
   keys and nonces (`subkeyInput_injective_domain`, `deriveSubkey_ne_of_ne`). Separating
   distinct `(k, n)` pairs within the same domain requires fixed key length
   (`subkeyInput_injective_of_same_key_size`), as variable-length unframed concatenation
   admits byte-boundary collisions (`subkeyInput_collision_of_varying_key_size`).
4. **Algorithm 1 parameterization (`main.tex:250-275`).** Algorithm 1 leaves the hash-to-PRNG
   seeding function, parameter/noise distributions, and aggregation map from final node states
   $\mathbf{x}(T) \in \mathbb{R}^d$ to mask matrix $S \in \mathbb{R}^{n \times d}$ unspecified.
   `KeyedGraphDynamics` exposes these as explicit structure fields so that all algebraic and
   secrecy theorems hold uniformly across all concrete instantiations, complemented by the
   concrete non-degenerate `2 × 2` witness `demoKeyedSystem` (`demoKeyedSystem_witness`).
5. **Plaintext translation vs. key nonlinearity in Section 5.3 (`main.tex:384`).** Section 5.3
   refers to the transformation as a "bijective, key-conditioned nonlinear mapping over
   continuous, real-valued tensors" while acknowledging that it does not satisfy formal
   indistinguishability. For a fixed key and nonce, Algorithm 1's encryption $X \mapsto X + S_{k,n}$
   is an affine translation in $X$ preserving pairwise plaintext differences
   (`encrypt_sub_encrypt`), with nonlinearity residing solely in the mask generator
   $(k, n) \mapsto S_{k,n}$. Consistent with Section 5.3's remark, any finite-key
   instantiation over continuous real tensors $\mathbb{R}^{n \times d}$ ($n, d \ge 1$) cannot
   satisfy `CiphertextIndist` or `PerfectlySecret` (`not_ciphertextIndist_toEncScheme`,
   `not_perfectlySecret_toEncScheme`), whereas uniform additive masking over a finite additive
   group does satisfy `PerfectlySecret` (`finiteAdditiveMaskScheme_perfectlySecret`).
