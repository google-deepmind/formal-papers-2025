# Invariant-Based Cryptography: Toward a General Framework (`arXiv:2505.08115`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stanislav Semenov, *Invariant-Based Cryptography: Toward a General
Framework* (`arXiv:2505.08115`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Invariant-Based Cryptography: Toward a General Framework*
- **Author(s)**: Stanislav Semenov
- **Copyright**: Copyright © 2025 Stanislav Semenov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08115 (`arXiv:2505.08115v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2505_08115` and are exported through the umbrella
module `Papers/arxiv_2505_08115.lean`:

- **`Papers/arxiv_2505_08115/DiscriminantScheme.lean`** — Formalizes Section 1 ("Symmetric
  Discriminant-Based Scheme", `main.tex:76-174`) and Section 2 ("Session Modes with Invariant
  Reuse", `main.tex:175-256`) over arbitrary commutative rings and integral domains (reusing
  Mathlib's `Cubic` and `Cubic.discr`).
- **`Papers/arxiv_2505_08115/CrossRatioScheme.lean`** — Formalizes Section 3.1–3.3 ("Symmetric
  Cross-Ratio Scheme", `main.tex:257-368`), Section 4 ("Extension to Finite Fields and Algebraic
  Structures", `main.tex:400-460`), and Section 6 ("Invariant-Based Puzzles and Constraint
  Embedding", `main.tex:561-588`), built on `TauCeti`'s projective line `OnePoint K`,
  `OnePoint.crossRatio`, and `PGL(2, K)` action.
- **`Papers/arxiv_2505_08115/ProjectiveMaskingSecurity.lean`** — Formalizes the paper's main
  theorem, **Theorem (Invariant Indistinguishability under Projective Masking)**
  (`main.tex:369-398`), together with finite-output conditioned masking, Bayesian posterior
  independence, exact recovery probability bounds, asymptotic negligibility, sharpness of hiding
  `z₄`, and the Section 5.2 commitment instantiation (`main.tex:480-491`), built on `Cslib` and
  `CslibFrontier` (`Cslib.Probability.PMF`, `Cslib.Probability.StatisticalDistance`,
  `Cslib.Crypto.Negligible`, `Cslib.Crypto.Game`, `Cslib.Crypto.Protocols.Commitment.Scheme`).

## Main Formalized Results

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §1 Cubic discriminant properties (`main.tex:78, 110-121`) | `cubicFromRoots_discr`, `cubicFromRoots_discr_eq_zero_iff`, `cubicFromRoots_discr_perm`, `cubicFromRoots_discr_translate` | `Δ(P) = ((a₁ - a₂)(a₁ - a₃)(a₂ - a₃))²`, vanishing iff repeated roots, `S₃`-invariance, translation invariance |
| §1.3 Discriminant & offset recovery (`main.tex:141-165`) | `mem_discriminantCandidates_iff`, `finite_and_ncard_discriminantCandidates_le_four`, `exists_four_discriminantCandidates_zmod13`, `finite_and_ncard_shiftedRoots_le_three`, `DiscriminantScheme.completeness`, `DiscriminantScheme.unique_auth_recovery`, `DiscriminantScheme.finite_and_ncard_bobRecoverCandidates_le_twelve` | Exact quartic candidate characterization (`≤ 4` roots, `≤ 3` shifts each, `≤ 12` total), completeness, unique `H_auth` disambiguation, concrete `ZMod 13` witness |
| §2.1 Derived Invariant Mode (`main.tex:179-219`) | `DerivedInvariantScheme.completeness` | Minimal-transmission recovery of `a₁` and `h` from `⟨a₂, a₃, y⟩` using `D = H_inv(S, z)` |
| §2.2 Shared Root Mode (`main.tex:220-256`) | `sharedRootMode_correctness` | Deterministic agreement on `y = P(t + h)` during invariant-free streaming |
| §3.1–3.3 Cross-ratio & Möbius invariance (`main.tex:275, 340-360`) | `projectiveCR_coe`, `projectiveCR_smul`, `affineCR_mobius_invariance`, `mobiusEval_scale` | Agreement of affine and projective cross-ratios and exact `PGL(2, K)` invariance |
| §3.2–3.3 Bob's recovery formula (`main.tex:293-297, 323-336`) | `affineCR_recoverZ4`, `affineCR_eq_iff_eq_recoverZ4`, `existsUnique_projectiveCR_eq`, `exists_affine_projectiveCR_eq_iff`, `CrossRatioScheme.correctness_projective`, `CrossRatioScheme.correctness_affine` | Exact correctness and uniqueness of Bob's rational formula for `z₄`, and end-to-end scheme correctness |
| **Theorem (Invariant Indistinguishability under Projective Masking)** (`main.tex:369-398`) | `pglMaskEquiv`, `singleSession_maskedTriple_eq_uniform`, `multiSession_maskedTriple_eq_uniform`, `maskedSessionTranscript_eq_uniform`, `maskedRandomTranscript_eq_uniform`, `finiteMaskedTriple_eq_uniform`, `invariant_indistinguishability_statisticallyClose`, `invariant_indistinguishability_advantage_zero`, `invariant_indistinguishability_asymptotic`, `invariant_posterior_eq_prior`, `invariant_recovery_prob_zmod`, `invariant_recovery_negligible`, `fourthPoint_reveals_invariant` | Sharp 3-transitivity bijection `PGL(2, K) ≃ (Fin 3 ↪ OnePoint K)`, exact uniformity across arbitrary `N` sessions, zero statistical distance and distinguishing advantage, asymptotic `Indistinguishable` security, posterior independence, exact `1 / (M - 1)` recovery probability and `Negligible` decay for `M(n) > 2 ^ n`, and deterministic recovery when `z₄` is exposed |
| §4 Finite fields & rings (`main.tex:400-460`) | `ringCrossRatioRel_iff_eq_ringRecoverZ4`, `finiteFieldExtension_recoverZ4` | Unit-denominator recovery over any commutative ring and finite field extension `AdjoinRoot f ≅ 𝔽_p[x] / (f(x))` |
| §5.2 Commitment instantiation (`main.tex:480-491`) | `crossRatioCommitment`, `crossRatioCommitment_perfectlyHiding`, `crossRatioCommitment_not_perfectlyBinding` | Perfect hiding of unkeyed projective-masking commitments and necessity of auxiliary hash binding |
| §6 Cross-ratio puzzle (`main.tex:561-588`) | `CrossRatioPuzzleSolution`, `crossRatioPuzzle_iff_univariate`, `crossRatioPuzzle_witness_zmod7` | Univariate reduction of the two-variable cross-ratio exponentiation puzzle and concrete `ZMod 7` witness |

## Formalization Notes

1. **Clarified root-recovery multiplicity (§1.3, `main.tex:141-145`)**: The paper remarks
   informally that solving $\Delta(a_1, a_2, a_3) = D$ for $a_1$ "typically yields up to two valid
   candidates." Over any integral domain with $a_2 \neq a_3$, the equation
   $\Delta(x, a_2, a_3) = D$ is a degree-4 polynomial in $x$ factoring into two quadratics
   $(x - a_2)(x - a_3) = \pm(a_1 - a_2)(a_1 - a_3)$, giving the guaranteed pair $\{a_1, a_2 + a_3 -
   a_1\}$ plus up to two roots from the negated sign, for an exact upper bound of 4 candidates
   (`Papers.arxiv_2505_08115.mem_discriminantCandidates_iff`,
   `Papers.arxiv_2505_08115.finite_and_ncard_discriminantCandidates_le_four`). All four distinct
   candidates occur over prime fields, as shown by
   `Papers.arxiv_2505_08115.exists_four_discriminantCandidates_zmod13` in `ZMod 13`.
2. **Evaluation point domain (§1.1–1.2, `main.tex:90, 102, 118`)**: The source denotes the derived
   evaluation point by $t = t(S, z) \in \mathbb{Q}$ while evaluating $P(t + h) \in \mathbb{Z}_M$.
   We formulate `DiscriminantScheme` directly with an evaluation map `evalPoint : Secret → Nonce →
   R` into the ambient ring `R`, and provide `Papers.arxiv_2505_08115.ratEvalPoint` mapping
   `q : ℚ` to `(q : K)` in any field `K` (matching `ZMod M` whenever `M` does not divide `q.den`).
3. **Projective vs. affine masking and information-theoretic strength (§3.2–3.3,
   `main.tex:291, 348, 369-398`)**: Following §3.2 (`main.tex:291`, distinct $z_1, z_2, z_3$) and
   §3.3 (`main.tex:348`, $\mathrm{PGL}_2(\mathbb{Z}_M)$ acting on $\mathbb{P}^1(\mathbb{Z}_M) =
   \mathbb{Z}_M \cup \{\infty\}$), we represent each session's visible points as an injection
   `Fin 3 ↪ OnePoint K` (`ValidCrossRatioSession`), and show unconditional non-vacuity of all-finite
   sessions for every prime $M \ge 5$ and every $I \in (\mathbb{Z}_M)^\times$
   (`exists_validAffineCrossRatioSession`). Because `PGL(2, K)` acts sharply 3-transitively on
   `OnePoint K`, the masked transcript distribution is identically uniform both on `OnePoint K`
   and when conditioned on avoiding poles (`finiteMaskedTriple_eq_uniform`), yielding exact zero
   distinguishing advantage against arbitrary (even computationally unbounded) adversaries and exact
   recovery probability `1 / (M - 1)` for a uniform $I \in (\mathbb{Z}_M)^\times$ (which is
   `Cslib.Crypto.Negligible` whenever $M(n) > 2^n$).
4. **Prose sections (§5, §7, Limitations, Conclusion)**: Sections 5 (except §5.2's commitment
   mechanism) and 7 present illustrative application scenarios and an informal taxonomy of
   candidate invariants without formal mathematical theorems, and are accordingly outside the
   formal theorem inventory.
