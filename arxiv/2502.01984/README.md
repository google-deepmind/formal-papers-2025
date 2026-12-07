# Efficient Covering Using Reed–Solomon Codes (`arXiv:2502.01984v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samin Riasat and Hessam Mahdavifar, *"Efficient Covering Using Reed--Solomon Codes"*, `arXiv:2502.01984v1`.

## Formalization Notes

The following two discrepancies appear in the compiled LaTeX source (`isit.tex`, `arXiv:2502.01984v1`) of Samin Riasat and Hessam Mahdavifar, *"Efficient Covering Using Reed--Solomon Codes"*:

### 1. Off-by-one upper loop bound in Algorithm 1 (`\label{alg:GRS-cover}`, `isit.tex` lines 151–163)

- **Source statement (`arXiv:2502.01984v1`)**: Algorithm 1 (`\GRScover(\CC, y)`, `isit.tex` lines 151–163) writes `for i = 1, ..., d - 1`, executing `d - 1 = n - k` decoding attempts (at `0, 1, ..., d - 2` punctures) before terminating. In the proof of Theorem 1 (`\label{thm:grs-cover}`, `isit.tex` line 200), the text notes that `\GRSdecode(\CC_i, y^{(i)})` is guaranteed to succeed at $i = d - 1$ punctures when $d_{\min}(\CC_{d - 1}) = 1$, which requires $d$ iterations ($0, 1, \dots, d - 1$ punctures, i.e., `for i = 0, ..., d - 1`).
- **Counterexample (`Papers/arxiv_2502_01984/Errata.lean`)**: Consider the genuine $[2, 1, 2]_3$ Reed–Solomon code `TauCeti.reedSolomonCode ![0, 1] 1` over $\mathbb{F}_3$ ($n = 2$, $k = 1$, $d = 2$) equipped with bounded-distance unique decoding (`boundedDistanceDecoder (ZMod 3)`, whose unique-decoding radius at length $2$ is $\lfloor (2 - 1)/2 \rfloor = 0$), and input vector $y = (0, 1) \in \mathbb{F}_3^2$. At $0$ punctures, $y$ is not a codeword, so unique decoding fails; the literal `d - 1 = 1`-iteration loop `grsCoverLiteral` then terminates without returning a codeword (`erratum1_grsCoverLiteral_eq_none`).
- **Formalization**: Running $d = n - k + 1$ iterations ($0, 1, \dots, d - 1$ punctures) in `grsCover` (`Papers/arxiv_2502_01984/CoveringAlgo.lean`) succeeds at $d - 1 = 1$ puncture and returns a codeword $c \in \mathcal{C}$ satisfying $d_{\mathrm{H}}(y, c) \le d - 1$ (`hammingDist_grsCover_le`, `erratum1_grsCover_succeeds`).

### 2. Off-by-one exponent in Corollary 1 (`\label{cor:union-lower-bound}`, `isit.tex` lines 581–587 and 608)

- **Source statement (`arXiv:2502.01984v1`)**: In the proof of Corollary 1 (`\label{cor:union-lower-bound}`, `isit.tex` line 608), the weight distribution of an $[n, k, d]_q$ MDS code is bounded as $A_w \le \binom{n}{w} q^{w - d}$, leading to the stated lower bound
  $$q^{k - n} \mathrm{Vol}_q(\tau, n) - \frac{q^{k - d}}{2} \sum_{w = d}^{2\tau} \binom{n}{w} \bigl[\mathrm{Vol}_q(\tau, w) - \mathrm{Vol}_q(w - \tau - 1, w)\bigr] \le q^{-n} \Bigl|\bigcup_{c \in \mathcal{C}} B(c, \tau)\Bigr|$$
  (`isit.tex` lines 581–591). For an $[n, k, d]_q$ MDS code, the sharp support-counting bound on codewords of weight $w \ge d$ is $A_w \le \binom{n}{w}(q^{w - d + 1} - 1) \le \binom{n}{w} q^{w - d + 1}$ (`TauCeti.LinearCode.weightDistribution_le_choose_mul_pow_of_isMDS`), which has exponent $w - d + 1$ rather than $w - d$.
- **Counterexample (`Papers/arxiv_2502_01984/Errata.lean`)**: On the genuine $[3, 1, 3]_5$ Reed–Solomon code `TauCeti.reedSolomonCode ![0, 1, 2] 1` over $\mathbb{F}_5$ ($n = 3$, $k = 1$, $d = 3$) at weight $w = d = 3$, the exact number of weight-$3$ codewords is $A_3 = 4 > \binom{3}{3} 5^{3 - 3} = 1$ (`erratum2_weightDistribution_gt`). Taking $\tau = 2 < d = 3$, the un-repaired lower bound formula with prefactor $\frac{q^{k - d}}{2} = \frac{5^{-2}}{2}$ evaluates to
  $$5^{-2} \cdot 61 - \frac{5^{-2}}{2} \cdot \bigl(1 \cdot (61 - 1) + 0\bigr) = \frac{61}{25} - \frac{30}{25} = \frac{31}{25} > 1,$$
  which strictly exceeds the true covered fraction $5^{-3} \bigl|\bigcup_{c \in \mathcal{C}} B(c, 2)\bigr| \le 1$ (`erratum2_cor1_unrepaired_false`).
- **Formalization**: Replacing $q^{w - d}$ with $q^{w - d + 1}$ gives the prefactor $\frac{q^{k - d + 1}}{2}$ in the lower bound:
  $$q^{k - n} \mathrm{Vol}_q(\tau, n) - \frac{q^{k - d + 1}}{2} \sum_{w = d}^{2\tau} \binom{n}{w} \bigl[\mathrm{Vol}_q(\tau, w) - \mathrm{Vol}_q(w - \tau - 1, w)\bigr] \le q^{-n} \Bigl|\bigcup_{c \in \mathcal{C}} B(c, \tau)\Bigr|$$
  for all $\tau < d$, proved in `coveringFraction_bounds` (`Papers/arxiv_2502_01984/SphereIntersection.lean`) and instantiated on the $[3, 1, 3]_5$ example in `erratum2_cor1_repaired_holds` (`Papers/arxiv_2502_01984/Errata.lean`).

## Source & Attribution

- **Title**: *Efficient Covering Using Reed--Solomon Codes*
- **Author(s)**: Samin Riasat, Hessam Mahdavifar
- **Copyright**: Copyright © 2025 Samin Riasat, Hessam Mahdavifar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01984 (`arXiv:2502.01984v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All mathematical definitions, algorithms, propositions, theorems, and corollaries in Sections II–IV of `arXiv:2502.01984v1` (`isit.tex`) are formalized in `namespace Papers.arxiv_2502_01984`:
  - **Section II**: Reed–Solomon (`rsEncode`) and Generalized Reed–Solomon (`grsEncode`) encoding maps, exact covering radius $\rho(\mathcal{C}) = d - 1$ (`coveringRadius_grsCode`), and average covering radius $\bar{\rho}(\mathcal{C})$ (`avgCoveringRadius`).
  - **Section III**: Prefix puncturing distance reduction (`hammingDist_prefixWord_le`) and minimum-distance reduction (`hammingMinDist_puncturedGRS_succ`), the black-box GRS decoder interface (`GRSDecoder`) instantiated for exact interpolation (`exactInterpolationDecoder`), bounded-distance unique decoding (`boundedDistanceDecoder`), and Guruswami–Sudan list decoding (`guruswamiSudanListDecoder`), Algorithm 1 (`grsCover`), Theorem 1 (`hammingDist_grsCover_le`), the Section III-A Guruswami–Sudan radius guarantee (`hammingDist_grsCover_le_guruswamiSudanRadius`), the baseline erasure-puncturing algorithm (`grsCoverBaseline`), and Conjecture 1 formalized as an explicit `Prop` predicate (`ConjecturePunctures`).
  - **Section IV**: Exact Hamming ball intersection cardinality $I(w, \tau)$ (`ballIntersectionCount`, `card_inter_hammingBall_eq_ballIntersectionCount`), the union lower bound of Theorem 2 (`card_biUnion_hammingBall_ge`), the upper bound on $I(w, \tau)$ (`ballIntersectionCount_le`), and the repaired coverage fraction bounds and $q$-ary entropy upper bound of Corollary 1 (`coveringFraction_bounds`, `coveringFraction_le_rpow_qaryEntropyBase`).
  - **Source discrepancies**: Two minor off-by-one discrepancies in `arXiv:2502.01984v1` (the loop bound in Algorithm 1 and an exponent in the MDS weight upper bound in Corollary 1) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes` and `Papers/arxiv_2502_01984/Errata.lean`.
- **Non-deductive sections**: Section IV-B (`\label{sec:quantization}`, informal future-work discussion on CP codes) and Section V (`\label{sec:simulation}`, Monte Carlo simulation tables and plots in `\label{tab:punctures}`) contain empirical simulation outputs and open directions rather than deductive mathematical statements.

## Module & Section Mapping

| Paper Section / Label (`arXiv:2502.01984v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Barrel export | `Papers/arxiv_2502_01984.lean` | Public re-export of all paper modules |
| Sec. II | `Papers/arxiv_2502_01984/Defs.lean` | `messageSpace`, `rsEncode`, `grsEncode`, `range_grsEncode_eq_grsCode`, `grsMinDist`, `coveringRadius_grsCode`, `avgCoveringRadius`, `avgCoveringRadius_le_coveringRadius` |
| Sec. III | `Papers/arxiv_2502_01984/CoveringAlgo.lean` | `prefixWord`, `puncturedGRS`, `hammingDist_prefixWord_le`, `hammingMinDist_puncturedGRS_succ`, `GRSDecoder`, `exactInterpolationDecoder`, `boundedDistanceDecoder`, `guruswamiSudanRadius`, `guruswamiSudanListDecoder`, `grsCover`, `punctureCount`, `hammingDist_grsCover_le`, `hammingDist_grsCover_le_guruswamiSudanRadius`, `grsCoverBaseline`, `avgPunctureCount`, `ConjecturePunctures` |
| Sec. IV | `Papers/arxiv_2502_01984/SphereIntersection.lean` | `ballIntersectionCount`, `card_inter_hammingBall_eq_ballIntersectionCount`, `two_mul_card_biUnion_hammingBall_ge`, `card_biUnion_hammingBall_ge`, `ballIntersectionCount_le`, `coveringFraction_bounds`, `coveringFraction_le_rpow_qaryEntropyBase` |
| Formalization notes counterexamples & adjusted formulations | `Papers/arxiv_2502_01984/Errata.lean` | `grsCoverLiteral`, `erratum1_grsCoverLiteral_eq_none`, `erratum1_grsCover_succeeds`, `erratum2_weightDistribution_gt`, `erratum2_cor1_unrepaired_false`, `erratum2_cor1_repaired_holds` |
