# Efficient Mod Approximation and Its Applications to CKKS Ciphertexts (`arXiv:2512.19951`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical constructions, algebraic identities,
linear-algebraic solvability guarantees, error-propagation bounds, and cryptographic packing
pipelines in Yufei Zhou, *Efficient Mod Approximation and Its Applications to CKKS Ciphertexts*
(`arXiv:2512.19951`). All formalized theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Efficient Mod Approximation and Its Applications to CKKS Ciphertexts*
- **Author(s)**: Yufei Zhou
- **Copyright**: Copyright © 2025 Yufei Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.19951 (`arXiv:2512.19951`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Structure

All declarations live in `namespace Papers.arxiv_2512_19951` and are re-exported from
`Papers/arxiv_2512_19951.lean`:

- **`Papers/arxiv_2512_19951/Defs.lean`** (§3, `main.tex:268-302`): Euclidean modular reduction
  `modP`, cyclotomic polynomial `Φ(X) = X^N + 1`, RLWE rings `ℛ` and `ℛ_t`, SIMD slot ring
  isomorphism `rlweModRing N t ≃+* (Fin N → ZMod t)`, cyclic slot rotation `slotRot`, complex
  conjugation `slotConj`, and the three-valued comparison function `comp`.
- **`Papers/arxiv_2512_19951/ModApproximation.lean`** (§4 & §7.1.1, `main.tex:304-382, 668-675`):
  Chebyshev polynomials of the first kind (Eqs. 1–2), affine map `f(x) = 2x/B - 1` (Eq. 3),
  full row rank `B + 1` of the `(B + 1) × (D + 1)` Chebyshev evaluation matrix for `0 < B ≤ D`
  (Eq. 4, `main.tex:378`), existence, uniqueness, and degree-monotonicity of the minimal
  `ℓ₂`-norm solution via `TauCeti.Analysis.InnerProductSpace.MoorePenrose`, scaling factor `δ`
  (Eq. 5), and the Chebyshev Paterson–Stockmeyer decomposition (`main.tex:354-365`).
- **`Papers/arxiv_2512_19951/SlotPacking.lean`** (§5.2–5.3, `main.tex:397-466`): `VecConcat`
  packing and rotation-mask unpacking (Eq. 6), binary-doubling repetitive repacking (Eqs. 7–8)
  with the `≤ 2ℓ` rotation bound, and `ImgConcat` complex-slot packing/unpacking (Eqs. 9–10)
  with sup-norm noise stability.
- **`Papers/arxiv_2512_19951/BitStack.lean`** (§5.4 & §7.2.2, `main.tex:468-536, 597-602, 794, 809`):
  mixed-radix and binary `BitStack` packing (Eq. 11), comparison-based `Extract` bit extraction
  (Eq. 12), floor-based `Switch` unpacking, recursive `ModP` unpacking (Eqs. 13–14) omitting
  `ModP` on the final layer, constant-folding and `repeatedDouble` multiplicative-depth
  optimization (Eqs. 15–17), and error-amplification / serial-depth bounds.
- **`Papers/arxiv_2512_19951/CRTStack.lean`** (§5.5–5.6, `main.tex:537-611`): direct and
  precomputed inner-product `CRTStack` packing (Eqs. 18–20), parallel `ModP` unpacking (Eq. 21),
  ring-isomorphism bridge to `ZMod.prodEquivPi`, independent per-layer error bounds, and
  end-to-end invertibility of the combined `VecConcat` → `CRTStack`/`BitStack` → `ImgConcat`
  pipelines (Figure 2, `main.tex:584, 607`).
- **`Papers/arxiv_2512_19951/Applications.lean`** (§6 & §7.3, `main.tex:613-652, 895-932`):
  exact `Floor`, `Ceil`, and `Round` identities (Eqs. 22–24) including tie-avoidance and
  nearest-integer optimality for all `x : ℤ` and `p > 0`, floor error scaling `ε / p`, and
  additive secret-share reconstruction (Eqs. 25–26, direct bridge to
  `Cslib.Crypto.Protocols.SecretSharing.additiveShare`, and arbitrary multi-way `ShareTree`
  range-reduction and exactness).
- **`Papers/arxiv_2512_19951/Witnesses.lean`**: unconditional non-degenerate witnesses
  instantiating every major construction on the paper's benchmark parameters (Tables 1–2, 9;
  Figure 2; Section 7.2.2).

Empirical hardware timings, OpenFHE/SEAL/Rubato benchmark measurements, and numerical plots in
Section 7 (`main.tex:655-935`) are experimental evaluations rather than mathematical theorems
and are outside the scope of formal proof (the algebraic identities and depth/error-propagation
claims referenced in Section 7 are formalized).

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2512_19951.*`) |
| :--- | :--- |
| §3.1 Cyclotomic ring & SIMD isomorphism (`L273-274`) | `cyclotomicPhi_two_pow`, `rlweModRing_equiv_pi`, `not_nonempty_rlweModRing_equiv_pi_nine` |
| §3.1 `ModP(x, p)` characterization (`L277`) | `modP`, `modP_spec`, `modP_unique`, `modP_add_modP` |
| §3.2 Cyclic rotation & conjugation (`L294-298`) | `slotRot`, `slotRot_add`, `slotRot_periodic`, `slotConj`, `norm_slotRot_le`, `norm_slotConj` |
| §4 Eqs. (1)–(2) Chebyshev `T_n` (`L325-331`) | `chebyshevT_eq_cos_arccos`, `chebyshevT_recurrence`, `chebyshevT_double_eval` |
| §4 Eq. (3) Domain map `2x/B - 1` (`L335`) | `domainMap`, `domainMap_mem_Icc`, `domainMap_fin_injective` |
| §4 Eq. (4) Chebyshev system & full rank (`L338-349, L378, L671`) | `chebyshevSystemMatrix_rank`, `exists_chebyshev_modP_solution`, `existsUnique_chebyshevMinNormSolution`, `chebyshevMinNormSolution_norm_antitone` |
| §4 Paterson–Stockmeyer decomposition (`L354-365`) | `patersonStockmeyer_source_formula_counterexample`, `patersonStockmeyer_repaired_eval`, `patersonStockmeyer_ccs_eval`, `patersonStockmeyer_ccs_degree_bounds` |
| §4 Eq. (5) Scaling factor `δ` (`L369-376`) | `scaled_chebyshevEval_eq`, `scaled_chebyshevEval_modP`, `exists_scaling_factor_lt_one`, `scaled_chebyshevEval_error_bound` |
| §5.2 Eq. (6) `VecConcat` unpack (`L408`) | `vecConcatPack`, `vecConcatUnpack`, `vecConcatUnpack_vecConcatPack`, `norm_vecConcatUnpack_sub_le` |
| §5.2 Eqs. (7)–(8) Repack & `≤ 2ℓ` rotations (`L427-435`) | `repeatVec_two_mul`, `repeatVec_binary_repack`, `repack_rotation_count_le` |
| §5.3 Eqs. (9)–(10) `ImgConcat` unpack (`L450-462`) | `imgConcat_scalar_re`, `imgConcat_scalar_im`, `imgConcatUnpackRe_pack`, `imgConcatUnpackIm_pack`, `norm_imgConcatUnpackRe_sub_le`, `norm_imgConcatUnpackIm_sub_le` |
| §5.4 Eq. (11) `BitStack` & mixed-radix pack (`L476-478`) | `mixedRadixPack`, `bitStackPack`, `bitStackPack_eq_mixedRadixPack`, `bitStackPack_lt` |
| §5.4 Eq. (12) `Extract` & `Switch` (`L488-496`) | `extractTopBit_ne_half`, `extractUpdate_correct`, `extractAllBits_correct`, `switchUnpack_correct` |
| §5.4 Eqs. (13)–(14) `BitStack` `ModP` unpack (`L504-512`) | `mixedRadixUnpack_mixedRadixPack`, `bitStackUnpack_bitStackPack`, `bitStack_step_real` |
| §5.4 Eqs. (15)–(17) Constant folding & doubling (`L518-535, L794, L809`) | `repeatedDouble_real`, `bitStack_constantFold_exact`, `bitStack_constantFold_error_amplification`, `bitStack_serial_error_step`, `bitStack_vs_crtStack_depth` |
| §5.5 Eqs. (18)–(21) `CRTStack` pack & unpack (`L549-578`) | `crtStackPack_eq_precomp`, `crtStackPack_modEq`, `crtStackUnpack_crtStackPack`, `crtStackPack_unique`, `crtStackPack_eq_prodEquivPi_symm`, `crtStackUnpack_approx_error` |
| §5.6 & Fig. 2 Combined packing (`L584, L607`) | `combineCRTPack`, `combineCRT_roundtrip`, `combineBitStackPack`, `combineBitStack_roundtrip` |
| §6.1 Eqs. (22)–(24) `Floor`, `Ceil`, `Round` (`L621-634, L897`) | `heFloor_eq_floor`, `heCeil_eq_ceil`, `heRound_comp_ne_half`, `heRound_eq_floor_add_half`, `heRound_nearest`, `heFloor_approx_error` |
| §6.2 Eqs. (25)–(26) & multi-way tree secret shares (`L643-651, L931`) | `secretShare_direct_reconstruct_cslib`, `secretShare_direct_reconstruct`, `secretShare_twoWay_reconstruct`, `ShareTree.evalMod_node_eq`, `ShareTree.allInternalSumsBounded_of_fanoutLe`, `ShareTree.eight_party_two_group_tree_spec` |

## Upstream Libraries Reused

- **Mathlib**: `Polynomial.Chebyshev.T`, `Polynomial.Chebyshev.T_real_cos`, `Matrix.vandermonde`,
  `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde` /
  `Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials`,
  `Matrix.det_of_isUpperTriangular`, `Polynomial.cyclotomic_prime_pow_eq_geom_sum`,
  `Ideal.quotientInfRingEquivPiQuotient`, `ZMod.prodEquivPi`, `EuclideanSpace`.
- **TauCeti**: `LinearMap.moorePenroseInverse`, `LinearMap.isMoorePenroseInverse_moorePenroseInverse`,
  `Matrix.rank_eq_finrank_range_toEuclideanLin`.
- **CslibFrontier**: `Cslib.Crypto.Protocols.SecretSharing.additiveShare`,
  `Cslib.Crypto.Protocols.SecretSharing.additiveReconstruct`,
  `Cslib.Crypto.Protocols.SecretSharing.additiveReconstruct_share`,
  `Cslib.Crypto.Protocols.SecretSharing.additiveAccessStructure`.

## Formalization Notes

1. **Chebyshev Paterson–Stockmeyer combination formula (`main.tex:362-364`, `arXiv:2512.19951`)**:
   In Section 4 (`main.tex:362-364`), the preprint writes
   $\tilde{f}(x) = f(x) + T_{k(2^{m-1}-1)}$, divides $\tilde{f}(x) = T_{k 2^{m-1}} q(x) + r(x)$,
   sets $\tilde{r}(x) = r(x) - T_{k(2^{m-1}-1)} = c(x) q(x) + s(x)$ and
   $\tilde{s}(x) = s(x) + T_{k(2^{m-1}-1)}$, and concludes
   $\tilde{f}(u) = (T_{k(2^{m-1}-1)}(u) + c(u)) q(u) + \tilde{s}(u) - T_{k(2^m - 1)}(u)$.
   This printed combination equation contains index/LHS transcription slips relative to the
   preceding division equations (and to Chen–Chillotti–Song, EUROCRYPT 2019):
   `patersonStockmeyer_source_formula_counterexample` exhibits a concrete valid instance
   (`k = 1`, `m = 2`, `D = 2`, `f = T_2`, `q = 1 ≠ 0`, `u = 0`) where the printed equality
   fails (`-1 ≠ 0`). We prove both the exact algebraic identity implied by `main.tex:362-363`
   (`patersonStockmeyer_repaired_eval`:
   `f̃(u) = (T_{k 2^{m-1}}(u) + c(u)) q(u) + s̃(u)`) and the repaired Chen–Chillotti–Song
   top-shifted identity (`f̃ = f + T_{k(2^m - 1)}`) together with its full recursive
   degree-reduction invariants (`patersonStockmeyer_ccs_eval`,
   `patersonStockmeyer_ccs_degree_bounds`).

2. **Primality hypothesis for the RLWE SIMD slot isomorphism (`main.tex:273-274`,
   `arXiv:2512.19951`)**:
   Section 3.1 (`main.tex:274`) states that when $t \equiv 1 \pmod{2N}$, the plaintext ring
   $\mathcal{R}_t = \mathbb{Z}_t[x]/(x^N + 1)$ is ring-isomorphic to $\mathbb{Z}_t^N$, leaving
   primality of $t$ (or existence of a primitive $2N$-th root of unity in $\mathbb{Z}_t$)
   implicit. For composite $t$, congruence modulo $2N$ alone is insufficient:
   `not_nonempty_rlweModRing_equiv_pi_nine` proves that for $N = 2$ and $t = 9$,
   $9 \equiv 1 \pmod{4}$ holds while $X^2 + 1$ has no root in $\mathbb{Z}_9$, ruling out any
   ring isomorphism $\mathcal{R}_9 \simeq+* \mathbb{Z}_9^2$. We formalize the exact
   prime-modulus isomorphism `rlweModRing_equiv_pi` (assuming `[Fact t.Prime]`, `0 < N`, and
   `2 * N ∣ t - 1`) as well as the general factorization version `cyclotomicQuotEquivPiOfFactor`
   for arbitrary commutative rings.

3. **Notation clarifications (`main.tex:406`, `main.tex:543`)**:
   In Section 5.2 (`main.tex:406`), the mask length for the $i$-th vector is written $d_i$ in
   prose while the vector lengths are named $n_1, \dots, n_d$ in `main.tex:399, 408`; our
   formalization uses `lens i` (`n_i`) consistently. In Section 5.5 (`main.tex:543`), the
   unpacking bound is that each element $a_i$ satisfies $0 \le a_i < P_i$ (`a i < P i`).
