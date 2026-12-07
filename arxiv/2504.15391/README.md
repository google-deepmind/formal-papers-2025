# MST3 Encryption Improvement with Three-Parameter Group of Hermitian Function Field

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Gennady Khalimov and Yevgen Kotukh, *"MST3 Encryption improvement with three-parameter group of Hermitian function field"* (`arXiv:2504.15391`).

All algebraic, function-field, cryptographic, and `𝔽_{3^6}` computational-validation results in the preprint are formalized and kernel-verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *MST3 Encryption improvement with three-parameter group of Hermitian function field*
- **Author(s)**: Gennady Khalimov, Yevgen Kotukh
- **Copyright**: Copyright © 2025 Gennady Khalimov, Yevgen Kotukh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.15391 (`arXiv:2504.15391v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2504_15391` and are re-exported by `Papers/arxiv_2504_15391.lean`:

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2504_15391.ThreeParamGroup` | Ambient extension group `S(α, β, γ)`, Hermitian subgroup `H(P_∞)`, `p`-Sylow subgroup `H₁(P_∞)`, cyclic quotient `H(P_∞)/H₁(P_∞) ≃* Kˣ`, faithful `GL(3, K)` / `PGL(3, K)` matrix representations, odd-characteristic parametrization, primitive-element trace-zero roots, `[H(P_∞), H(P_∞)] = H₁(P_∞)`, and homomorphism impossibility for `f₁, f₂`. |
| `Papers.arxiv_2504_15391.HermitianFunctionField` | Isomorphism `H(P_∞) ≃* hermitianDecompositionGroup`, equality with the stabilizer of the unique infinite place `P_∞`, Suzuki vs. Hermitian order comparison, involution `ζ(x) = x / y`, `ζ(y) = 1 / y`, and full automorphism group order `|Aut(Herm / 𝔽_{q²})| = q³(q² - 1)(q³ + 1)`. |
| `Papers.arxiv_2504_15391.MST3Scheme` | Mixed-radix covers, tame additive logarithmic signatures, `KeyGen`/`Encrypt`/two-phase `Decrypt`, `Cslib.Crypto.Protocols.ExplicitCoinPKE` and `Cslib.Crypto.PKE` instantiations with `0`-correctness and `γ`-spreadness, coin/parameter search-space cardinalities, and disproof of literal product-level `f₁`/`f₂` encryption. |
| `Papers.arxiv_2504_15391.ValidationExample` | Irreducibility of `g(z) = z⁶ + 2z + 2` over `𝔽_3`, explicit construction of `𝔽_{3^6}` with primitive element `α` (`orderOf = 728`), all entries of Tables 1–3, kernel-verified Steps 1–18 on `(Q₁, Q₂) = (379, 17)`, literal-encryption failure witness, and non-vacuity witness for the Hermitian function field over `𝔽_{3^6}`. |

## Upstream Libraries Reused

- **`TauCeti`**: `TauCeti.IsHermitianCoordinates`, `TauCeti.hermitianTranslations`, `TauCeti.mem_hermitianTranslations`, `TauCeti.exists_isHermitianCoordinates`, `TauCeti.FiniteField.natCard_pow_add_self_eq`, `TauCeti.FiniteField.exists_pow_add_self_eq`, `TauCeti.FiniteField.exists_add_neg_one_pow_mul_pow_eq`, `TauCeti.neg_pow_expChar_pow`, `TauCeti.pow_pow_eq_self_of_pow_sq_eq_self`, plus Riemann–Roch, divisor/place, and automorphism infrastructure from `TauCeti.FieldTheory.FunctionField.*`.
- **`CslibFrontier`**: `Cslib.Crypto.Protocols.ExplicitCoinPKE`, `Cslib.Crypto.Protocols.ExplicitCoinPKE.DeltaCorrect`, `Cslib.Crypto.Protocols.ExplicitCoinPKE.GammaSpread`, `Cslib.Crypto.PKE`, `Cslib.Crypto.PKE.Correct`, and `Cslib.Probability.PMF.uniformOfFintype_apply`.
- **`Mathlib`**: finite fields, `AdjoinRoot`, `Sylow`, `QuotientGroup`, `commutator`, `Matrix.GeneralLinearGroup`, `ProjectiveGeneralLinearGroup`, `Real.logb`, and `Fintype` / `Nat.card`.

## 1:1 Correspondence with Source Preprint

Line references refer to `paper.md` (`arXiv:2504.15391`).

| Source section / item (`paper.md`) | Lean declaration(s) in `Papers.arxiv_2504_15391` |
| :--- | :--- |
| Full automorphism group order `ord Aut(Herm) = q³(q²-1)(q³+1)` (line 31) | `natCard_aut_hermitian` |
| Decomposition group `H(P_∞)`, affine action, order `q³(q²-1)` (lines 31–39) | `hermitianDecompositionGroup`, `hermitianAffineAut`, `hermitianSubgroupEquivDecompositionGroup`, `natCard_hermitianDecompositionGroup`, `hermitianDecompositionGroup_eq_stabilizer` |
| Comparison `q² < q³(q²-1)` with Suzuki 2-group order (lines 25, 82) | `suzuki_order_lt_hermitian` |
| Three-parameter group law `S(α₁,β₁,γ₁)·S(α₂,β₂,γ₂)` and inverses (lines 42–46, 96–104, 164–174) | `HermitianExtGroup`, `HermitianExtGroup.instGroup`, `HermitianExtGroup.natCard_hermitianExtGroup`, `HermitianExtGroup.hermitianSubgroup`, `HermitianExtGroup.inv_gamma_of_mem_hermitianSubgroup`, `HermitianExtGroup.not_inv_formulaA_of_ne` |
| Odd-characteristic representation `γ = β^{q+1}/2 + γ'` (lines 48–50, 90–92) | `HermitianExtGroup.hermitianSubgroupOddEquiv`, `HermitianExtGroup.primitiveRoot_pow_add_self_eq_zero`, `HermitianExtGroup.primitiveRoot_bijOn_nonzero_traceZero`, `HermitianExtGroup.primitiveRoot_repeats_at_q_sub_one` |
| Unique `p`-Sylow subgroup `H₁(P_∞)` of order `q³` (lines 52–61) | `HermitianExtGroup.hermitianSylowSubgroup`, `HermitianExtGroup.natCard_hermitianSylowSubgroup`, `HermitianExtGroup.hermitianSylow`, `HermitianExtGroup.sylow_eq_hermitianSylow`, `map_hermitianSylowSubgroup_eq_translations` |
| Faithful matrix representation in `GL(3, K)` / `PGL(3, K)` (lines 61–76) | `HermitianExtGroup.toMatrix3`, `HermitianExtGroup.toGL3`, `HermitianExtGroup.toGL3_injective`, `HermitianExtGroup.toPGL3`, `HermitianExtGroup.toPGL3_injective` |
| Cyclic quotient `H(P_∞) / H₁(P_∞)` of order `q²-1` (line 79) | `HermitianExtGroup.hermitianQuotientEquivUnits`, `HermitianExtGroup.isCyclic_hermitianQuotient`, `HermitianExtGroup.hermitianQuotient_generated_by_diag`, `hermitianTranslations_sylow_and_cyclic_quotient` |
| Involution `ζ(y) = y/z, ζ(z) = 1/z` in `Aut(Herm)` (line 81) | `hermitianInvolution`, `hermitianInvolution_apply_x`, `hermitianInvolution_apply_y`, `hermitianInvolution_sq` |
| Key generation, covers, tame additive LS, maps `f₁, f₂`, `g₁, g₂` (lines 110–134) | `Cover`, `Cover.eval_conjugate`, `TameAddLogSig`, `mst3MapF1`, `mst3MapF2`, `MST3KeySetup`, `MST3PublicKey`, `MST3SecretKey` |
| Encryption `(y₁, y₂, y₃, y₄)` and two-phase decryption (lines 136–153, 320–373) | `mst3Encrypt`, `mst3Decrypt`, `mst3_phase1_beta`, `mst3_phase2_gamma`, `mst3Decrypt_encrypt`, `mst3ExplicitCoinPKE`, `mst3ExplicitCoinPKE_toPKE_correct`, `mst3ExplicitCoinPKE_deltaCorrect_zero` |
| Security search-space bounds and spreadness (lines 377–387) | `card_coinSpace`, `card_tauParamSpace`, `recover_message_from_coins`, `mst3ExplicitCoinPKE_gammaSpread` |
| `𝔽_{3^6}` field construction `g(z) = z⁶ + 2z + 2`, primitive `α` (line 159) | `gPoly`, `irreducible_gPoly`, `F729`, `F729.adjoinRootEquiv`, `F729.alpha_root`, `F729.orderOf_alphaUnit` |
| Computational validation Tables 1–3 and Steps 1–18 (lines 175–373) | `valV1LogSig`, `valV1LogSig_bijective`, `valV2LogSig`, `valSetup`, `val_steps_4_5_inverses`, `val_mixedRadix`, `val_steps_8_to_18`, `hermitian_nonvacuity_F729` |

## Formalization Notes

1. **Maps `f₁`, `f₂` and ciphertext coordinates `y₃`, `y₄` (`paper.md:121–130, 149–150, 274, 324–325`, `arXiv:2504.15391`)**:
   Steps 6 and 8 describe `f₁(S(w₁, w₂, w₂^{q+1}/2)) = S(1, w₂, w₂^{q+1}/2)` and `f₂(S(w₁, w₂, w₂^{q+1}/2)) = S(1, 0, w₂)` as homomorphisms, and the encryption section writes `y₃ = f₁(w₁'(Q₁))` and `y₄ = f₂(w₂'(Q₂))`. Over every finite field `𝔽_{q²}`, neither `f₁` nor `f₂` respects multiplication (`Papers.arxiv_2504_15391.HermitianExtGroup.not_mul_map_f1`, `Papers.arxiv_2504_15391.HermitianExtGroup.not_mul_map_f2`). More strongly, the commutator subgroup of `H(P_∞)` equals `H₁(P_∞)` (`Papers.arxiv_2504_15391.HermitianExtGroup.commutator_hermitianSubgroup`) and every group homomorphism `H(P_∞) →* G₁` is trivial (`Papers.arxiv_2504_15391.HermitianExtGroup.hom_hermitianSubgroup_to_unitriangular_eq_one`). Evaluating `f₁, f₂` literally on the cover products `w₁'(Q₁), w₂'(Q₂)` breaks decryption (`Papers.arxiv_2504_15391.exists_mst3Decrypt_encryptLiteral_ne`); on the preprint's own `𝔽_{3^6}` test vector `(Q₁, Q₂) = (379, 17)`, literal evaluation yields `D*(Q).beta = α^{72} ≠ α^{32}` and `D*(Q₂).gamma = α^4 ≠ α^2` (`Papers.arxiv_2504_15391.val_literal_encryption_fails`). By contrast, the preprint's actual numerical outputs in Step 11 (`y₃ = S(1, α^{394}, α^{383})`, `y₄ = S(1, 0, α^{692})`) are the componentwise-mapped cover products `(w₁.map f₁).eval Q₁` and `(w₂.map f₂).eval Q₂`, for which decryption is exact (`Papers.arxiv_2504_15391.mst3Decrypt_encrypt`, `Papers.arxiv_2504_15391.mst3ExplicitCoinPKE_deltaCorrect_zero`, `Papers.arxiv_2504_15391.val_steps_8_to_18`).

2. **Ambient three-parameter extension group vs. `H(P_∞)` (`paper.md:46, 96–104, 134, 172, 314`, `arXiv:2504.15391`)**:
   The group operation at line 96 and the inverse formula at line 101 form a group `HermitianExtGroup K p n` of order `q⁴(q² - 1)` on all of `Kˣ × K × K`, containing `H(P_∞)` as an index-`q` subgroup. The simplified inverse formula `S(α⁻¹, -α⁻¹β, α^{-(q+1)}γ^q)` (lines 46, 104, 172) agrees with the group inverse precisely on `H(P_∞)` (`Papers.arxiv_2504_15391.HermitianExtGroup.inv_gamma_of_mem_hermitianSubgroup`) and disagrees outside it (`Papers.arxiv_2504_15391.HermitianExtGroup.not_inv_formulaA_of_ne`). The protocol operates in this ambient extension group: `f₂` lands in the central subgroup `Z₀ = {S(1, 0, γ) : γ ∈ K}`, and the validation plaintext `x = S(α¹, α², α³)` lies outside `H(P_∞)` (`Papers.arxiv_2504_15391.valMessage_not_mem_hermitianSubgroup`).

3. **Coordinate naming with `TauCeti` (`paper.md:34–38`)**:
   The preprint writes the Hermitian equation as `z^q + z = y^{q+1}`, whereas `TauCeti.IsHermitianCoordinates K q x y` uses `y^q + y = x^{q+1}`; accordingly, `TauCeti` coordinates `(x, y)` correspond to the preprint's `(y, z)`.

4. **Primitive-element index range for `γ^q + γ = 0` (`paper.md:92`, `arXiv:2504.15391`)**:
   Line 92 lists `γ_i = λ^{(q+1)/2 + k(q+1)}` for `k = 0, …, q - 1`. In odd characteristic, `k = 0, …, q - 2` bijects onto the `q - 1` nonzero solutions (`Papers.arxiv_2504_15391.HermitianExtGroup.primitiveRoot_bijOn_nonzero_traceZero`), while `k = q - 1` repeats the `k = 0` solution (`Papers.arxiv_2504_15391.HermitianExtGroup.primitiveRoot_repeats_at_q_sub_one`); the remaining solution is `γ = 0`.

5. **Minor typographical slips in the preprint (`paper.md:79, 334, 350`, `arXiv:2504.15391`)**:
   Line 79 prints `ς(y) = α z` for the quotient generator `ς(y) = α y, ς(z) = α^{q+1} z` (`Papers.arxiv_2504_15391.HermitianExtGroup.hermitianQuotient_generated_by_diag`, `Papers.arxiv_2504_15391.hermitianTranslations_sylow_and_cyclic_quotient`). Line 334 prints `D*(Q) = S(α^0, α^{23}, α^{408})`, a digit transposition of the true `β`-coordinate `α^{32}` used three lines later (`v₁(Q₁) = α^{32} = (202211)`, line 337; verified in `Papers.arxiv_2504_15391.val_steps_8_to_18`). Line 350 prints `γ₁'(Q₁)⁻¹` for `g₁'(Q₁)⁻¹`.

6. **Image of Table 1's `v₂` (`paper.md:110, 175, 199–213`, `arXiv:2504.15391`)**:
   While Steps 1–2 describe `v_{kn(2)} ∈ F_q ⊂ F_{q²}`, Table 1 populates `v₂` over the 27-element `𝔽_3`-subspace `span{1, α, α²} ⊂ F729`, whose image contains `α` (satisfying `α^{27} ≠ α` and `α^{27} + α ≠ 0`, proved in `Papers.arxiv_2504_15391.valV2LogSig_not_subfield`). Because `Z₀ = {S(1, 0, γ) : γ ∈ K}` is central in `G₁`, the general correctness theorem `Papers.arxiv_2504_15391.mst3Decrypt_encrypt` requires only injectivity of `v₂` into `K` and holds verbatim for Table 1's `v₂`.

7. **Exact parameter space size for `τ` vectors (`paper.md:119, 384`, `arXiv:2504.15391`)**:
   Line 384 quotes `(q²)²` for brute-force search over a `τ` vector; since line 119 draws `τ_{i,1}, τ_{i,2} ∈ Kˣ`, the exact cardinality is `(q² - 1)² < (q²)²` (`Papers.arxiv_2504_15391.card_tauParamSpace`).
