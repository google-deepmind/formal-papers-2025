# Adaptively Secure Distributed Broadcast Encryption with Linear-Size Public Parameters

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Unconditional Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Kwangsu Lee, *Adaptively Secure Distributed Broadcast
Encryption with Linear-Size Public Parameters* (`arXiv:2505.17527`, 2025).

All definitions, constructions, correctness proofs, hybrid security reductions, concrete and
asymptotic bounds, counterexample witnesses, and joint non-vacuity witnesses live inside
`namespace Papers.arxiv_2505_17527`, building directly on `Mathlib`, `Cslib`, and
`CslibFrontier`.

## Source & Attribution

- **Title**: *Adaptively Secure Distributed Broadcast Encryption with Linear-Size Public Parameters*
- **Author(s)**: Kwangsu Lee
- **Copyright**: Copyright © 2025 Kwangsu Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.17527 (`arXiv:2505.17527v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2505_17527/CompositeBilinearGroup.lean` | Composite-order (`N = p₁ p₂ p₃`) bilinear groups, subgroup orthogonality, non-degeneracy, CRT ring isomorphism, SD and GSD assumptions, and concrete `zmodBilinearGroup` instantiation. |
| `Papers/arxiv_2505_17527/Primitives.lean` | Independent `Fin`-indexed PMF sampling (`sampleFin`), SKE and OMI security (plus unconditionally OMI-secure `otpSKE`), DBE syntax and correctness, semi-static / adaptive / active-adaptive security models, and pairwise-independent hash families (`affineHashFamily`). |
| `Papers/arxiv_2505_17527/Construction.lean` | Linear-size semi-static scheme `dbeSS`, generic Gentry–Waters transform `gwTransform`, adaptive scheme `dbeAD`, honest-key and valid-key correctness proofs, and `dbeSS_validKeyCorrect_counterexample`. |
| `Papers/arxiv_2505_17527/SemiStaticHybrids.lean` | Hybrid games `ssGame0`..`ssGame5` and `ssHybrid0`/`ssHybrid1`, `ssGame0_eq_ssGame1`, `lem_g0_g1_sign_counterexample`, SD reduction (`lem:dbe-ss-g1-g2`), semi-functional header equivalence, and `ssHybrid1_eq_ssHybrid0_succ` (`lem:dbe-ss-h1-h2`). |
| `Papers/arxiv_2505_17527/SemiStaticSecurity.lean` | GSD reduction (`lem:dbe-ss-h0-h1`), shifted Vandermonde bijection and union bound (`lem:dbe-ss-g3-g4`), Leftover Hash Lemma extraction (`lem:dbe-ss-g4-g5`), and Theorem 1 (`dbeSS_semiStaticAdvantage_le`, `dbeSS_semiStaticallySecure`). |
| `Papers/arxiv_2505_17527/AdaptiveHybrids.lean` | Eager adaptive key pre-sampling equivalence (`adaptiveGame_eq_eager`), Gentry–Waters slot splitting (`sampleFin_gwSplit`) and `(u, z)` involution (`gw_u_z_reparam`), hybrids `gwAdGame0`..`gwAdGame4`, and OMI SKE reduction (`gwSKEReduction`, `advantage_gwSKEReduction`). |
| `Papers/arxiv_2505_17527/AdaptiveSecurity.lean` | Semi-static reduction `gwSSReduction` (`advantage_gwSSReduction`), Lemma `lem:conv-ss-to-ad`, Corollary (Adaptive Security), exact active-adaptive to adaptive reduction `aaToAdReduction` (`lem:conv-ad-to-aa`), Corollary (Active-Adaptive Security), and joint non-vacuity witness `dbeSS_dbeAD_joint_nonvacuity`. |
| `Papers/arxiv_2505_17527.lean` | Root entry point re-exporting all seven submodules. |

## Paper-to-Lean Correspondence

Every compiled definition, assumption, construction, lemma, theorem, and corollary in
`main.tex` (`arXiv:2505.17527`) is formalized under
`namespace Papers.arxiv_2505_17527`:

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition: Symmetric Key Encryption (`main.tex:282-300`) | `SKEScheme`, `SKEScheme.Correct`, `otpSKE`, `otpSKE_correct` |
| Definition `def:ske-omi-sec`: OMI Security (`main.tex:302-323`) | `OMIAdversary`, `omiGame`, `omiAdvantage`, `OMISecure`, `otpSKE_omiAdvantage_eq_zero` |
| Section 2.2: Bilinear Groups of Composite Order (`main.tex:326-350`) | `CompositeBilinearGroup`, `CompositeBilinearGroup.crtEquiv`, `zmodBilinearGroup` |
| Assumption: Subgroup Decision, SD (`main.tex:354-367`) | `SDInstance`, `sdGame0`, `sdGame1`, `sdAdvantage`, `SDAssumption` |
| Assumption: General Subgroup Decision, GSD (`main.tex:369-382`) | `GSDInstance`, `gsdGame0`, `gsdGame1`, `gsdAdvantage`, `GSDAssumption` |
| Definition: Distributed Broadcast Encryption (`main.tex:400-438`) | `DBEScheme`, `DBEScheme.HonestCorrect`, `DBEScheme.ValidKeyCorrect` |
| Definition `def:dbe-ss-sec`: Semi-Static Security (`main.tex:454-484`) | `SemiStaticAdversary`, `semiStaticGame`, `semiStaticAdvantage`, `SemiStaticallySecure` |
| Definition `def:dbe-ad-sec`: Adaptive Security (`main.tex:498-534`) | `AdaptiveAdversary`, `runAdaptiveQueries`, `adaptiveGame`, `adaptiveAdvantage`, `AdaptivelySecure` |
| Lemma `lem:conv-ss-to-ad`: Semi-Static to Adaptive (`main.tex:536-539`) | `gwTransform_adaptiveAdvantage_le`, `gwTransform_adaptivelySecure`, `exists_adaptivelySecure_of_semiStaticallySecure` |
| Definition `def:dbe-aa-sec`: Active-Adaptive Security (`main.tex:548-589`) | `ActiveAdaptiveAdversary`, `runActiveAdaptiveQueries`, `activeAdaptiveGame`, `activeAdaptiveAdvantage`, `ActiveAdaptivelySecure` |
| Lemma `lem:conv-ad-to-aa`: Adaptive to Active-Adaptive (`main.tex:591-594`) | `aaToAdReduction`, `activeAdaptiveGame_eq_adaptiveGame_aaToAdReduction`, `activeAdaptiveAdvantage_eq_adaptiveAdvantage`, `activeAdaptivelySecure_of_adaptivelySecure` |
| Section 4.1 (`sec:dbe-ss-scheme`): `DBE_SS` & Correctness (`main.tex:601-695`) | `dbeSS`, `dbeSS_isValid_honest`, `dbeSS_honestCorrect`, `dbeSS_validKeyCorrect_of_nonzero`, `dbeSS_validKeyCorrect_counterexample` |
| Section 4.2 (`sec:dbe-ad-scheme`): `DBE_AD` & Correctness (`main.tex:697-762`) | `gwTransform`, `dbeAD`, `gwTransform_honestCorrect`, `gwTransform_validKeyCorrect` |
| Theorem `thm:dbe-ss-sec`: Semi-Static Security (`main.tex:788-879`) | `dbeSS_semiStaticAdvantage_le`, `AsymptoticDBEParams`, `dbeSS_semiStaticallySecure` |
| Lemma `lem:dbe-ss-g0-g1`: `G_0 = G_1` (`main.tex:881-930`) | `ssGame0_eq_ssGame1`, `lem_g0_g1_sign_counterexample` |
| Lemma `lem:dbe-ss-g1-g2`: `G_1 ≈ G_2` under SD (`main.tex:932-965`) | `sdReduction`, `advantage_ssGame1_ssGame2_eq_sdAdvantage` |
| Lemma `lem:dbe-ss-h0-h1`: `H_{η,0} ≈ H_{η,1}` under GSD (`main.tex:967-1013`) | `gsdReduction`, `gsdAvgReduction`, `advantage_ssHybrid0_ssHybrid1_le`, `advantage_ssGame2_ssGame3_le_gsdAvg` |
| Lemma `lem:dbe-ss-h1-h2`: `H_{η,1} = H_{η+1,0}` (`main.tex:1015-1035`) | `ssHybrid1_eq_ssHybrid0_succ` |
| Lemma `lem:dbe-ss-g3-g4`: `G_3 ≈ G_4` (`main.tex:1037-1072`) | `advantage_ssGame3_ssGame4_le` |
| Lemma `lem:dbe-ss-g4-g5`: `G_4 ≈ G_5` (`main.tex:1074-1094`) | `ssGame5_eq_uniform`, `guessingAdvantage_ssGame5`, `advantage_ssGame4_ssGame5_le` |
| Corollary: Adaptive Security of `DBE_AD` (`main.tex:1096-1099`) | `dbeAD_adaptiveAdvantage_le`, `dbeAD_adaptivelySecure` |
| Corollary: Active-Adaptive Security of `DBE_AD` (`main.tex:1104-1107`) | `dbeAD_activeAdaptiveAdvantage_le`, `dbeAD_activeAdaptivelySecure` |
| Joint Non-Degenerate Non-Vacuity Witness | `canonicalAsymptoticDBEParams`, `dbeSS_dbeAD_joint_nonvacuity` |

## Formalization Notes

During formalization of `arXiv:2505.17527` (`main.tex`), two
compiled-source claims required sharpening under the paper's standing hypotheses, each paired
with an unconditional formal counterexample witness and a sharp repaired theorem:

1. **Valid-key correctness of `DBE_SS` when `α ≡ 0 (mod p₁)` (`main.tex:429-437, 618-619, 645-649`, `arXiv:2505.17527`)**:
   In `Setup` (`main.tex:618-619`), `α` is sampled uniformly from `ℤ_N` and `Y_L` uniformly from
   `G_{p₃}`. When `α ≡ 0 (mod p₁)`, the public-parameter check element `U_{L+1-j} = u^{α^{L+1-j}} Y_{L+1-j}`
   has trivial `G_{p₁}` component (`u^0 = 1`), so `IsValid` accepts a malicious public key with
   arbitrary `G_{p₁}` component in `V_j` and trivial `V_{j,k} = 1`, causing decryption to recover
   the wrong pairing factor. We formalize this counterexample unconditionally in
   `Papers.arxiv_2505_17527.dbeSS_validKeyCorrect_counterexample` (using
   `zmodBilinearGroup 2 3 5`), prove that honest-key correctness
   (`Papers.arxiv_2505_17527.dbeSS_honestCorrect`) holds unconditionally for all `α ∈ ℤ_N`, and
   prove the sharp valid-key correctness theorem
   `Papers.arxiv_2505_17527.dbeSS_validKeyCorrect_of_nonzero` whenever `crt₁ α ≠ 0` and
   `Y_L ≠ 1` (which occurs with probability `(1 - 1/p₁)(1 - 1/p₃)` over `Setup`, or `1` when
   `α` is sampled from `ℤ_N^*` and `Y_L` from `G_{p₃} \ {1}`).

2. **Missing inverse exponent in Lemma `lem:dbe-ss-g0-g1` (`main.tex:908`, `arXiv:2505.17527`)**:
   In the proof of `lem:dbe-ss-g0-g1` (`main.tex:908`), the compiled text writes
   `V_{i,j} = U_j^{γ'_i} U_{j+i} Y'_{i,j}` for the shifted public-key components, omitting the
   inverse on `U_{j+i}`. Substituting `γ'_i = γ_i + α^i` into `U_j^{γ_i} Y'_{i,j}` requires
   `U_j^{γ'_i} U_{j+i}^{-1} Y'_{i,j}` so that `u^{α^j (γ_i + α^i)} · u^{-α^{j+i}} = u^{α^j γ_i}`.
   We prove that the literal formula without the inverse disagrees in `G_{p₁}` in
   `Papers.arxiv_2505_17527.lem_g0_g1_sign_counterexample` (on `zmodBilinearGroup 3 2 5`), and
   prove exact distributional identity `Papers.arxiv_2505_17527.ssGame0_eq_ssGame1` with the
   corrected inverse `U_{j+i}^{-1}`.

## Modeling and Notation Notes

- **Hybrid index notation (`main.tex:798-809, 1016`)**:
  In the hybrid summary (`main.tex:798-809`) and the statement of `lem:dbe-ss-h1-h2`
  (`main.tex:1016`), the symbol `k` appears where the hybrid index `η` is intended, and
  `U_{L+1-i}` is written where the accompanying proofs (`main.tex:986, 1027-1031, 1048-1051`)
  consistently use `i ∈ {1, …, 2L}` and exponent `+i`. The formalization follows the consistent
  `η` and `+i` convention used in the proofs.
- **Concrete statistical error terms and SKE admissibility**:
  In the concrete security bound `dbeSS_semiStaticAdvantage_le`, we make explicit the exact
  statistical probability of sampling degenerate elements in `ℤ_{p₂}` that are absorbed into
  negligible error asymptotically: `R₂ = 1` in `lem:dbe-ss-h0-h1` (`2 / p₂` per GSD hop,
  `4L / p₂` across `2L` hops), `a_j = 0` or `a_j = a_k` in the shifted Vandermonde bijection
  of `lem:dbe-ss-g3-g4` (`L (2L + 1) / p₂`), and `crt₂ c = 0` plus the Leftover Hash Lemma
  extraction distance in `lem:dbe-ss-g4-g5` (`1 / p₂ + √(2^λ / p₂) / 2`). All terms are
  explicitly combined and proved negligible in `dbeSS_semiStaticallySecure` whenever
  `2^λ / p₂` is negligible (`AsymptoticDBEParams.hEntropy`). For `gwTransform`, the OMI SKE
  reduction (`advantage_gwSKEReduction`) records explicitly that `S.genKey = uniformOfFintype D.CK`
  and all same-length key pairs are valid SKE challenges (both satisfied unconditionally by the
  One-Time Pad `otpSKE`).
