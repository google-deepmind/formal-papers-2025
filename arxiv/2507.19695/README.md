# Polar Coding and Linear Decoding (`arXiv:2507.19695v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Geraldo A. Barbosa, *"Polar Coding and Linear Decoding"*
(`arXiv:2507.19695v1`), proved completely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2507_19695`.

## Source & Attribution

- **Title**: *Polar Coding and Linear Decoding*
- **Author(s)**: Geraldo A. Barbosa
- **Copyright**: Copyright © 2025 Geraldo A. Barbosa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19695v1 (`arXiv:2507.19695v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, algebraic identities, channel-polarization
theorems, binary-erasure and Gaussian channel formulas, polar generator matrices, exact minimum
Hamming distance bounds, linear-system erasure/bit-flip decoding characterizations, and
repeated-transmission expectations appearing in `arXiv:2507.19695v1`.

Where printed equations in the preprint contain factor, sign, or notation discrepancies, we prove
both a compiling counterexample/disproof to the literal printed formula and the repaired
mathematical theorem (see [`## Formalization Notes`](#formalization-notes)). Empirical laptop
Mathematica timing curves and Monte Carlo simulation tables in the preprint — specifically the
empirical timing fit Eq. (12), simulation Tables 1–2, and plotted empirical histograms
(Figs. 1–7) — are hardware/simulation measurements rather than mathematical theorems and are
therefore outside formal proof scope; the mathematical phenomena underlying them (single-erasure
decodability, erasure position dependence at weight $2$, expected affected-channel count $N p$,
and geometric expected transmissions $1/(1-p_f)$) are proved in full.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2507_19695` | Thin umbrella re-exporting all four submodules. |
| `Papers.arxiv_2507_19695.Polarization` | BEC capacity splitting (Eqs. (1)–(4)), geometric polarization theorem, logistic sigmoid fit (Eq. (5)), and normalized inverse-derivative channel density (Eqs. (6)–(7)). |
| `Papers.arxiv_2507_19695.Channels` | Base-2 discrete mutual information (Eqs. (22)–(27)), BEC kernel and capacity (Eqs. (8)–(9)), BPSK-AWGN Gaussian overlap integrals and flip probability (Eqs. (28)–(32)), $\sigma \leftrightarrow \epsilon$ calibration, expected affected-channel counts (Eqs. (10), (34)–(35)), and counterexamples. |
| `Papers.arxiv_2507_19695.Encoding` | Arıkan kernel $F_0$ (Eqs. (13)–(14)), Kronecker powers $F^{\otimes n}$ (Eqs. (16), (19)), reverse-shuffle $R[2^n]$ and bit-reversal $B[2^n]$ (Eq. (15)), generator matrices $G_p[2^n]$ (Eq. (17)) and $G[2^n]$ (Eq. (20)), explicit $N = 4, 8$ codewords (Eq. (21)), and exact `TauCeti.LinearCode` minimum Hamming distance. |
| `Papers.arxiv_2507_19695.LinearDecoding` | BEC linear decoding (Eq. (11)), algebraic unique-decodability criteria, minimum-distance and single-erasure guarantees, rank failure bound, erasure position dependence, unmasked vs. masked bit-flip systems (Eq. (33)), and geometric repeated-transmission expectation. |

## Formalized Results

All declarations live in `namespace Papers.arxiv_2507_19695`.

| Source item | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Eq. (1) | `becUpperCapacity`, `becLowerCapacity`, `bec_martingale_avg`, `becLowerCapacity_lt_becUpperCapacity_iff`, `becUpperCapacity_eq_becLowerCapacity_iff` | One-step BEC splitting $I^+ = 2I_0 - I_0^2$, $I^- = I_0^2$, martingale conservation $(I^+ + I^-)/2 = I_0$, and strict separation iff $I_0 \in (0, 1)$. |
| Eqs. (2)–(4) | `becCapacityList`, `becCapacity`, `becCapacityList_one`, `becCapacityList_two`, `becCapacityList_three`, `mean_becCapacity` | Recursive BEC capacity tree (with `k/2` parent length matching Eqs. (3)–(4)), exact $N = 2, 4, 8$ formulas, and $n$-step martingale conservation. |
| Polarization phenomenon | `becPotential_one_step_contraction`, `mean_becPotential_le`, `tendsto_becUnpolarizedChannels_fraction`, `tendsto_becGoodChannels_fraction`, `tendsto_becBadChannels_fraction` | Geometric contraction of $\sqrt{I(1-I)}$ by $\sqrt{3}/2$ per step and convergence of unpolarized, good, and bad channel fractions to $0$, $I_0$, and $1 - I_0$. |
| Eq. (5) | `logisticChannelFit`, `logisticChannelFit_eq` | Logistic sigmoid fit $y(x) = (1 + e^{-k(x - \mu)})^{-1}$ via `Real.sigmoid`. |
| Eq. (6) | `hasDerivAt_logisticChannelFit`, `inv_deriv_logisticChannelFit` | Exact derivative $y'(x) = \frac{k}{4\cosh^2(k(x-\mu)/2)}$ and inverse-derivative density proportionality. |
| Eq. (7) | `normalizedChannelDensity`, `normalizedChannelDensity_eq_const_div_deriv`, `integral_normalizedChannelDensity`, `normalizedChannelDensity_pos`, `normalizedChannelDensity_symm`, `normalizedChannelDensity_ge_center`, `polarization_and_density_witness` | Normalized channel density $D_{\mathrm{norm}}(x)$ integrating to $N$ on $[0, N]$, positive, symmetric about $\mu$, minimized at $\mu$, with concrete $N = 1024$ benchmark witness. |
| Eq. (8) | `becKernel`, `becKernel_apply_none`, `becKernel_apply_some_self`, `becKernel_apply_some_ne` | BEC transition kernel on `ZMod 2 → PMF (Option (ZMod 2))` (with fourth line repaired to $P[Y=1\mid X=1]=1-\epsilon$). |
| Eq. (9) | `mutualInfo_becKernel`, `eq9_literal_counterexample` | Exact BEC mutual information $I(X; Y) = 1 - \epsilon$ on `Cslib.Probability.PMF.mutualInfo` and counterexample to the printed $= p_e$. |
| Eqs. (10), (34)–(35) | `expected_affected_channels` | Exact expected count $\sum_S \lvert S\rvert p^{\lvert S\rvert}(1-p)^{N-\lvert S\rvert} = N p$ of erased or flipped coordinates. |
| Eq. (11) | `erasureDecodeSolutions`, `IsUniquelyErasureDecodable`, `isUniquelyErasureDecodable_iff_linearIndependent_rows`, `isUniquelyErasureDecodable_iff_no_nonzero_codeword_supported_in`, `isUniquelyErasureDecodable_empty`, `isUniquelyErasureDecodable_of_card_lt_hammingMinDist`, `not_isUniquelyErasureDecodable_of_card_gt` | Linear-equation BEC decoding, row-independence and codeword-support equivalences, noiseless recovery, minimum-distance single-trial guarantee, and Singleton/rank failure bound. |
| Table 1 & erasure discussion | `halfRate_single_erasure_decodable`, `halfRate_even_erasures_decodable`, `halfRate_erasure_position_dependence`, `linear_decoding_eight_witness` | Guaranteed single-erasure recovery for half-rate polar codes at every $N = 2^{n+1}$, decodability of arbitrary even-column erasure sets, and weight-$2$ erasure position dependence for $N \ge 4$. |
| Eqs. (13)–(14) | `arikanKernel`, `arikanKernel_mul_self`, `arikanKernel_det`, `vecMul_arikanKernel_eq` | Arıkan kernel $F_0 = \begin{pmatrix}1 & 0 \\ 1 & 1\end{pmatrix}$ over $\mathbb{F}_2$, involutivity $F_0^2 = I_2$, $\det F_0 = 1$, and $(u_1, u_2) F_0 = (u_1 + u_2, u_2)$. |
| Eq. (15) | `unshuffleEquiv`, `reverseShuffleMatrix`, `vecMul_reverseShuffleMatrix_four`, `bitRevEquiv`, `bitReversalMatrix`, `bitReversalMatrix_transpose`, `bitReversalMatrix_mul_self`, `bitReversalMatrix_succ_eq` | Reverse-shuffle $R[2^n]$ (odd/even separation), symmetric involutive bit-reversal $B[2^n]$, and Arıkan's recursion $B[2^{n+1}] = R[2^{n+1}](I_2 \otimes B[2^n])$. |
| Eqs. (16), (19) | `polarTransformMatrix`, `polarTransformMatrix_succ_submatrix_finProdTwoEquiv`, `polarTransformMatrix_succ_submatrix_twoProdFinEquiv`, `polarTransformMatrix_mul_self`, `isUnit_polarTransformMatrix` | $n$-fold Kronecker power $F^{\otimes n}$ (matching Eq. (19) rather than the doubling `Nest` in Eq. (16)), right and left Kronecker factorizations, and involutivity $(F^{\otimes n})^2 = I_{2^n}$. |
| Eqs. (17), (20)–(21) | `polarGeneratorPerm`, `polarGeneratorShuffle`, `polarGeneratorPerm_two_eq_shuffle`, `polarGeneratorPerm_three_ne_shuffle`, `polarGeneratorShuffle_two_entries`, `encode_four_eq`, `encode_eight_eq` | Generators $G_p[2^n] = B[2^n] F^{\otimes n}$ and $G[2^{n+1}] = R[2^{n+1}]^T F^{\otimes (n+1)}$, agreement at $N = 4$, divergence at $N = 8$, explicit $G[4]$, and exact Eq. (21) codewords $x[4]$ and $x[8]$. |
| Polar code distance & code identity | `hammingNorm_polarTransformRow`, `hammingNorm_vecMul_polarTransformMatrix_ge_of_min`, `polarLinearCode`, `finrank_polarLinearCode`, `hammingMinDist_polarLinearCode_eq_inf'`, `halfRate_polarCode_perm_eq_shuffle`, `hammingMinDist_halfRate_polarCode` | Row Hamming weights $2^{\mathrm{wt}_2(i)}$, inductive coset weight bound, `TauCeti.LinearCode` dimension and exact minimum distance, identity of the half-rate codes from Eqs. (17) and (20), and exact $d_{\min} = 2$. |
| Eqs. (22)–(27) | `mutualInfo_eq_entropy_fst_sub_condEntropy_swap`, `mutualInfo_symm`, `mutualInfo_eq_double_sum`, `mutualInfo_eq_sum_cond_fst`, `mutualInfo_channelJoint_eq_sum`, `uniform_binary_output_marginal`, `mutualInfo_uniform_binary_of_output_sum_one`, `eq25_line2_literal_counterexample`, `eq26_second_equality_counterexample`, `eq27_literal_counterexample` | Base-2 mutual-information identities via `CslibFrontier.Probability.MutualInformation`, repaired symmetric binary-input capacity formula, and counterexamples to literal Eqs. (25) line 2, (26), and (27). |
| Eqs. (28)–(32) & $\sigma \leftrightarrow \epsilon$ calibration | `bpskPdf`, `bpskPdf_true_eq`, `bpskPdf_false_eq`, `awgnFlipProb`, `awgn_pos_bit_flip_prob`, `awgn_neg_bit_flip_prob`, `awgn_total_flip_prob`, `eq32_literal_disproof`, `existsUnique_sigma_awgnFlipProb`, `existsUnique_sigma_erfc_eq` | BPSK-AWGN Gaussian densities via `ProbabilityTheory.gaussianPDFReal`, exact tail integrals $\frac{1}{2}\mathrm{erfc}(1/(\sigma\sqrt{2}))$ via `TauCeti.Real.erfc`, total flip probability, disproof of literal Eq. (32), and unique $\sigma \leftrightarrow \epsilon$ calibration via `Real.erfInv`. |
| Eq. (33) & Gaussian flip script | `bitFlipDecodeSolutions`, `bitFlipDecodeSolutions_nonempty_iff`, `bitFlipDecodeSolutions_eq_singleton_iff`, `maskedFlipDecodeSolutions`, `maskedFlipDecodeSolutions_eq_erasureDecodeSolutions` | Consistency and uniqueness of unmasked additive-error systems $u' G = u G + e$, and exact set equality between the paper's `ReplacePart`-masked Gaussian flip system and BEC erasure decoding. |
| Repeated transmissions | `becLinearDecodeFailProb`, `becLinearDecodeFailProb_mem_Ico`, `hasSum_geometric_transmissions`, `tsum_geometric_transmissions`, `expected_transmissions_becLinearDecode` | Single-trial failure probability $p_f \in [0, 1)$ and exact geometric expected transmission count $\sum_{k=0}^\infty (k + 1) p_f^k (1 - p_f) = 1 / (1 - p_f)$. |

## Formalization Notes

During formalization of `arXiv:2507.19695v1`, several printed formulas and script conventions
required clarification or repair; every discrepancy below is backed by a compiling counterexample
or structural equivalence theorem under standard Lean axioms:

1. **BEC transition table and capacity (Eq. (8) line 4 and Eq. (9), `arXiv:2507.19695v1`)**:
   The fourth line of Eq. (8) prints $P[Y = 0 \mid X = 1] = 1 - p_e$ in place of
   $P[Y = 1 \mid X = 1] = 1 - p_e$, and Eq. (9) concludes
   $I[X; Y] = 1 - P[Y = e \mid X = 0] = p_e$ instead of $1 - p_e$.
   `Papers.arxiv_2507_19695.eq9_literal_counterexample` proves at $\epsilon = 0$ that
   $I(X; Y) = 1 - \epsilon = 1 \neq 0 = \epsilon$, and
   `Papers.arxiv_2507_19695.mutualInfo_becKernel` proves the standard formula
   $I(X; Y) = 1 - \epsilon$ for all $\epsilon \in [0, 1]$.

2. **Mutual-information expansion (Eq. (25) line 2, `arXiv:2507.19695v1`)**:
   Line 2 of Eq. (25) writes $\sum_{x, y} P(y \mid x) P(y) \log_2(P(y, x) / P(y))$ in place of
   $\sum_{x, y} P(y \mid x) P(x) \log_2(P(y \mid x) / P(y))$.
   `Papers.arxiv_2507_19695.eq25_line2_literal_counterexample` proves that on the noiseless
   binary channel with uniform input, $I(X; Y) = 1$ while the printed sum evaluates to $0$. The
   corrected identity is proved in `Papers.arxiv_2507_19695.mutualInfo_channelJoint_eq_sum`.

3. **Output marginal identity (Eq. (26) second equality, `arXiv:2507.19695v1`)**:
   For a uniform binary input, $P(y) = \frac{1}{2}(P(y \mid 0) + P(y \mid 1))$
   (`Papers.arxiv_2507_19695.uniform_binary_output_marginal`), which equals $1/2$ only when
   $P(y \mid 0) + P(y \mid 1) = 1$. `Papers.arxiv_2507_19695.eq26_second_equality_counterexample`
   proves that on the BEC with $\epsilon = 1/4$, $P(Y = e) = 1/4 \neq 1/2$.

4. **Missing factor $1/2$ in symmetric binary mutual information (Eq. (27), `arXiv:2507.19695v1`)**:
   Under $P(x) = 1/2$ and $P(y) = 1/2$, $I(X; Y) = \frac{1}{2} \sum_{x, y} P(y \mid x) \log_2(2 P(y \mid x))$
   (`Papers.arxiv_2507_19695.mutualInfo_uniform_binary_of_output_sum_one`), whereas Eq. (27)
   omits the leading factor $1/2$. `Papers.arxiv_2507_19695.eq27_literal_counterexample` proves
   that on the noiseless binary channel (where $P(y) = 1/2$ holds), $I(X; Y) = 1$ while the
   unscaled sum equals $2$.

5. **Factor-of-2 discrepancy in total BPSK-AWGN bit-flip probability (Eq. (32), propagating to Eq. (35) and $\sigma \leftrightarrow \epsilon$ calibration, `arXiv:2507.19695v1`)**:
   Both individual overlap integrals equal
   $P_{+1\text{ flip}} = P_{-1\text{ flip}} = \frac{1}{2}\mathrm{erfc}(1 / (\sigma \sqrt{2}))$
   (`Papers.arxiv_2507_19695.awgn_pos_bit_flip_prob`,
   `Papers.arxiv_2507_19695.awgn_neg_bit_flip_prob`), so their equiprobable average in Eq. (31)
   is $P_e(\sigma) = \frac{1}{2}\mathrm{erfc}(1 / (\sigma \sqrt{2}))$
   (`Papers.arxiv_2507_19695.awgn_total_flip_prob`), rather than
   $\mathrm{erfc}(1 / (\sigma \sqrt{2}))$ as printed in Eq. (32).
   `Papers.arxiv_2507_19695.eq32_literal_disproof` proves that
   $P_e(\sigma) < \mathrm{erfc}(1 / (\sigma \sqrt{2}))$ for every $\sigma > 0$. Both the
   exact calibration equation $P_e(\sigma) = \epsilon$ (for $\epsilon \in (0, 1/2)$) and the
   unscaled equation $\mathrm{erfc}(1/(\sigma\sqrt{2})) = \epsilon$ (for $\epsilon \in (0, 1)$)
   have unique positive solutions (`Papers.arxiv_2507_19695.existsUnique_sigma_awgnFlipProb`,
   `Papers.arxiv_2507_19695.existsUnique_sigma_erfc_eq`).

6. **Relationship between Eq. (17) ($G_p[2^n] = B[2^n] F^{\otimes n}$) and Eq. (20) ($G[2^{n+1}] = R[2^{n+1}]^T F^{\otimes (n+1)}$) (`arXiv:2507.19695v1`)**:
   The two generator matrices coincide at $N = 4$
   (`Papers.arxiv_2507_19695.polarGeneratorPerm_two_eq_shuffle`) but differ as matrices for
   $N = 8$ (`Papers.arxiv_2507_19695.polarGeneratorPerm_three_ne_shuffle`, entry $(1, 2)$).
   Nevertheless, `Papers.arxiv_2507_19695.halfRate_polarCode_perm_eq_shuffle` proves that for
   every block length $N = 2^{n+1}$ ($n \ge 0$), both matrices generate the **exact same**
   half-rate linear code on the suffix information set $\{2^n, \dots, 2^{n+1}-1\}$ — namely the
   span of all odd-indexed rows of $F^{\otimes(n+1)}$ — with identical minimum Hamming distance
   $d_{\min} = 2$ (`Papers.arxiv_2507_19695.hammingMinDist_halfRate_polarCode`).

7. **Unmasked vs. masked bit-flip linear systems (Eq. (33) and Gaussian-flip script, `arXiv:2507.19695v1`)**:
   For an additive error $y = u G + e$ with unknown error locations, the unmasked linear system
   $u' G = y$ with fixed frozen bits is consistent if and only if $e$ is itself a codeword
   (`Papers.arxiv_2507_19695.bitFlipDecodeSolutions_nonempty_iff`) and recovers $u$ uniquely if
   and only if $e = 0$ (`Papers.arxiv_2507_19695.bitFlipDecodeSolutions_eq_singleton_iff`).
   In the Gaussian-flip Mathematica script, `ReplacePart` overwrites the
   flipped positions on both sides of `Reduce` with the same values;
   `Papers.arxiv_2507_19695.maskedFlipDecodeSolutions_eq_erasureDecodeSolutions` proves that
   this masked linear system has the exact same solution set as BEC erasure decoding on the
   flipped coordinate set.

## Upstream Declarations Reused

- **Mathlib**: `Real.sigmoid`, `Real.hasDerivAt_sigmoid`, `ProbabilityTheory.gaussianPDFReal`,
  `ZMod 2`, `Matrix.kronecker`, `hammingNorm`, `hammingDist`, `MeasureTheory.integral`,
  `intervalIntegral`, `HasSum`, `hasSum_coe_mul_geometric_of_norm_lt_one`,
  `hasSum_geometric_of_lt_one`.
- **TauCeti**: `TauCeti.Real.erf`, `TauCeti.Real.erfc`, `Real.erfInv`,
  `TauCeti.Real.tendsto_erf_atTop`, `LinearCode`, `Matrix.generatedBy`,
  `Matrix.isGeneratorMatrix_generatedBy`, `Matrix.mem_generatedBy_iff`,
  `LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent`,
  `Set.hammingMinDist`, `Set.hammingMinDist_le_hammingNorm`,
  `Set.le_hammingMinDist_iff_hammingNorm`.
- **Cslib**: `Cslib.Probability.PMF.uniformOfFintype`,
  `Cslib.Probability.PMF.uniformOfFintype_apply`.
- **CslibFrontier**: `Cslib.Probability.PMF.entropy`,
  `Cslib.Probability.PMF.conditionalEntropy`, `Cslib.Probability.PMF.mutualInfo`,
  `Cslib.Probability.PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy`,
  `Cslib.Probability.PMF.mutualInfo_map_swap`.
