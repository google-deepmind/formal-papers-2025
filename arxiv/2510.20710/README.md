# Formalization of *On the inclusion properties for harmonic error functions* (`arXiv:2510.20710v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following mathematical statement and proof discrepancies appear in the compiled LaTeX source of
Şahsene Altınkaya and Sibel Yalçın, *On the inclusion properties for harmonic error functions*
(`SA_SY_2023_Harmonik.tex`, `arXiv:2510.20710v1`, dated October 23, 2025). For each item, a compiling
counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a
repaired formalization are provided in `Papers/arxiv_2510_20710/`.

1. **Theorem 1 (`SA_SY_2023_Harmonik.tex:164–207`, `arXiv:2510.20710v1`) —
   Univalence and sense-preservingness of $f$ under Eq. (6)**:
   Condition Eq. (6) (`CoeffSumLeTwo`) implies $f \in \mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$
   and ensures that the operator image $C_\lambda^k \mathcal{ERF}$ belongs to $\mathcal{SH}$ whenever
   $|b_1| < 1$ (which holds automatically for $0 < \gamma < 1$; note that at $\gamma = 0$ and
   $b_1 = 1$, $f(z) = z + \overline{z}$ satisfies Eq. (6) while
   $C_\lambda^k \mathcal{ERF}(z) = z + \overline{z} \notin \mathcal{SH}$). However, Eq. (6) does not
   imply that $f$ itself is univalent or sense-preserving on $\mathbb{U}$: the coefficient weight
   `coeffWeightA k lam γ n` contains the factorial denominator $(2n-1)(n-1)!$ and tends to $0$ as
   $n \to \infty$ (`coeffWeightA_tendsto_zero`), so Eq. (6) does not dominate
   $\sum_{n=2}^\infty n |a_n| + \sum_{n=1}^\infty n |b_n|$ as written in lines `184–203`.
   - **Counterexamples**: `Papers.arxiv_2510_20710.erratum1_concrete_counterexample`
     ($k = \lambda = 1$, $\gamma = 0$, $f(z) = z - \frac{17}{10} z^5$) and
     `Papers.arxiv_2510_20710.not_theorem1_univalent_sensePreserving` (universal over all
     $k, \lambda \in \mathbb{N}_0$ and $0 \le \gamma < 1$, with $b_1 = 0$ and
     $C_\lambda^k \mathcal{ERF}(z) \neq 0$ on $\mathbb{U} \setminus \{0\}$) in
     [ErrataCounterexamples.lean](Papers/arxiv_2510_20710/ErrataCounterexamples.lean).
   - **Repair**: `Papers.arxiv_2510_20710.isInClassESH_of_coeffSumLeTwo` proves
     $f \in \mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$, and
     `Papers.arxiv_2510_20710.alShaqsiDarusErF_isInClassSH_of_coeffSumLeTwo` (with corollary
     `alShaqsiDarusErF_isInClassSH_of_pos`) establishes $C_\lambda^k \mathcal{ERF} \in \mathcal{SH}$
     in [Sufficiency.lean](Papers/arxiv_2510_20710/Sufficiency.lean).

2. **Theorem 3 (`SA_SY_2023_Harmonik.tex:315–372`, `arXiv:2510.20710v1`) — Unconditioned distortion
   bounds for $f$**:
   In lines `350–360`, the proof assumes that `coeffWeightA k lam γ 2 ≤ coeffWeightA k lam γ n`
   for all $n \ge 2$, which fails for large $n$ because `coeffWeightA k lam γ n → 0`. Consequently,
   $|f(z)|$ is unbounded on $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ at every
   nonzero point $z \in \mathbb{U}$, and both the upper and lower distortion bounds fail
   universally for $f$.
   - **Counterexamples**: `Papers.arxiv_2510_20710.erratum2_concrete_upper`
     ($f(z) = z + \frac{21}{32} z^4$ at $z = \frac{9}{10}$),
     `Papers.arxiv_2510_20710.erratum2_concrete_lower` ($f(z) = z - \frac{216}{125} z^5$ at
     $z = \frac{9}{10}$), `Papers.arxiv_2510_20710.unbounded_norm_on_classESHBar`,
     `Papers.arxiv_2510_20710.not_theorem3_upper_distortion`, and
     `Papers.arxiv_2510_20710.not_theorem3_lower_distortion` in
     [ErrataCounterexamples.lean](Papers/arxiv_2510_20710/ErrataCounterexamples.lean).
   - **Repairs**: `Papers.arxiv_2510_20710.distortion_alShaqsiDarusErF_upper` and
     `Papers.arxiv_2510_20710.distortion_alShaqsiDarusErF_lower` prove unconditional distortion
     bounds for the operator image $C_\lambda^k \mathcal{ERF}$, while
     `Papers.arxiv_2510_20710.distortion_upper_of_weight_ge_two` and
     `Papers.arxiv_2510_20710.distortion_lower_of_weight_ge_two` establish the exact Theorem 3
     distortion bounds for $f$ when all active coefficients of degree $n \ge 2$ have weights at
     least `coeffWeightA k lam γ 2` in [DistortionCovering.lean](Papers/arxiv_2510_20710/DistortionCovering.lean).

3. **Corollary 1 (`SA_SY_2023_Harmonik.tex:374–384`, `arXiv:2510.20710v1`) — Unconditioned covering
   disk for $f$**:
   Because the lower distortion bound of Theorem 3 fails for $f$ (and $f$ need not be univalent),
   the claimed covering disk does not hold unconditionally for
   $f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$, even when $f$ is also
   univalent and sense-preserving.
   - **Counterexample**: `Papers.arxiv_2510_20710.not_corollary1_covering` ($k = 2$, $\lambda = 1$,
     $\gamma = 0$, $f(z) = z - \frac{1}{5} z^5 \in \mathcal{E}S_{\overline{\mathcal{H}}}(2, 1, 0)
     \cap \mathcal{SH}$, where $\frac{4}{5}$ lies in the claimed covering disk of radius
     $\frac{13}{16}$ while $\frac{4}{5} \notin f(\mathbb{U})$) in
     [ErrataCounterexamples.lean](Papers/arxiv_2510_20710/ErrataCounterexamples.lean).
   - **Repairs**: `Papers.arxiv_2510_20710.covering_alShaqsiDarusErF` and
     `Papers.arxiv_2510_20710.covering_alShaqsiDarusErF_of_pos` establish unconditional covering
     disks for $C_\lambda^k \mathcal{ERF}$, while
     `Papers.arxiv_2510_20710.covering_of_injOn_of_weight_ge_two` recovers the exact Corollary 1
     covering disk for univalent weight-bounded $f$ in
     [DistortionCovering.lean](Papers/arxiv_2510_20710/DistortionCovering.lean). Joint non-vacuity of all repaired
     hypotheses is proved in `Papers.arxiv_2510_20710.nonvacuity_standing_hypotheses` in
     [ErrataCounterexamples.lean](Papers/arxiv_2510_20710/ErrataCounterexamples.lean).

4. **Theorem 4 (`SA_SY_2023_Harmonik.tex:386–464`, `arXiv:2510.20710v1`) — Constant extremal-function
   signs and unconditioned countable series convergence**:
   (a) Lines `396–400` write $h_n(z) = z - \frac{(1-\gamma)(2n-1)(n-1)!}{n^k(n-\gamma)
   \binom{n+\lambda-1}{\lambda}} z^n$ ($n \ge 2$) and $g_n(z) = z + \frac{(1-\gamma)(2n-1)(n-1)!}
   {n^k(n+\gamma)\binom{n+\lambda-1}{\lambda}} \overline{z}^n$ ($n \ge 1$) with fixed signs,
   violating the alternating signs $(-1)^n$ and $(-1)^{n-1}$ required by Eq. (5) for even
   indices $n \ge 2$.
   (b) Because the coefficient weights decay to $0$, arbitrary sequences $X_n, Y_n \ge 0$ with
   $\sum_{n=1}^\infty (X_n + Y_n) = 1$ do not guarantee convergence of
   $\sum_{n=1}^\infty (X_n h_n(z) + Y_n g_n(z))$ on $\mathbb{U} \setminus \{0\}$.
   - **Counterexamples**: `Papers.arxiv_2510_20710.not_hasAlternatingForm_literalPaperH_even`,
     `Papers.arxiv_2510_20710.not_hasAlternatingForm_literalPaperG_even`, and
     `Papers.arxiv_2510_20710.divergent_extremal_comb` in
     [ErrataCounterexamples.lean](Papers/arxiv_2510_20710/ErrataCounterexamples.lean).
   - **Repairs**: Alternating-sign extremal functions `extremalH` and `extremalG` in
     [ExtremalFunctions.lean](Papers/arxiv_2510_20710/ExtremalFunctions.lean), exact `HasSum` extremal representation
     `Papers.arxiv_2510_20710.isInClassESHBar_iff_hasSum_extremal` in
     [ExtremalRepresentation.lean](Papers/arxiv_2510_20710/ExtremalRepresentation.lean), and exact extreme-point
     characterization `Papers.arxiv_2510_20710.extremePoints_classESHBarOnBall` in
     [ExtremePoints.lean](Papers/arxiv_2510_20710/ExtremePoints.lean).

5. **Theorem 5 proof (`SA_SY_2023_Harmonik.tex:470–510`, `arXiv:2510.20710v1`) — Unconditioned
   countable convex combinations**:
   Convexity over $\mathbb{R}$ (`convex_classESHBar`, `convex_classESHBarOnBall`) and closure
   under finite convex combinations (`finset_convex_comb_mem_classESHBar`) hold unconditionally.
   However, the proof in lines `471–509` forms a countable convex combination
   $\sum_{i=1}^\infty t_i f_i(z)$ ($\sum_{i=1}^\infty t_i = 1$) without convergence hypotheses, which
   can diverge at every $z \in \mathbb{U} \setminus \{0\}$.
   - **Counterexample**: `Papers.arxiv_2510_20710.divergent_convex_comb` ($t_i = 2^{-(i+1)}$,
     $f_i = h_{i+1}$) in [ErrataCounterexamples.lean](Papers/arxiv_2510_20710/ErrataCounterexamples.lean).
   - **Repair**: `Papers.arxiv_2510_20710.tsum_convex_comb_mem_classESHBar` proves countable
     convex-combination closure under explicit coefficient-series and pointwise convergence
     hypotheses, with non-vacuity established in
     `Papers.arxiv_2510_20710.tsum_convex_comb_nonvacuity` in [Convexity.lean](Papers/arxiv_2510_20710/Convexity.lean).

   *(Proof note on Theorem 6, `SA_SY_2023_Harmonik.tex:516–560`: the theorem statement holds as
   formalized in `IsInClassESHBar.bernardiOp`, while lines `550–557` of the source proof omit the
   factor $n^k$ in the displayed inequality and Eq. (10) writes $\frac{1+c}{z^c}\int_0^z t^{c-1}
   f(t)\,dt$ for real $c \ge 0$, which is formalized without branch cuts via the radial integral
   `bernardiOp c f z = (c + 1) ∫ u in 0..1, u ^ (c - 1) * f (u * z)` agreeing with the path
   integral for natural $c \ge 1$ in `bernardiOp_eq_path_integral`.)*

## Source & Attribution

- **Title**: *On the inclusion properties for harmonic error functions*
- **Author(s)**: Şahsene Altınkaya, Sibel Yalçın
- **Copyright**: Copyright © 2025 Şahsene Altınkaya, Sibel Yalçın (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20710v1 (`arXiv:2510.20710v1`, October 23, 2025); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, operators, function classes, theorems, and corollary in Şahsene Altınkaya and Sibel Yalçın, *On the inclusion properties for harmonic error functions* (`arXiv:2510.20710v1`). All declarations live inside `namespace Papers.arxiv_2510_20710` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

- **Verified unconditionally**: Section 1 definitions (`normErrorFunc`, $\mathcal{H}$, $\mathcal{SH}$, $\mathcal{SH}^0$, $C_\lambda^k$, $C_\lambda^k \mathcal{ERF}$, $\mathcal{E}S_{\mathcal{H}}$, $\mathcal{E}S_{\overline{\mathcal{H}}}$), Theorem 1's membership conclusion $f \in \mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$ (`isInClassESH_of_coeffSumLeTwo`), Theorem 2 (`isInClassESHBar_iff_coeffSumLeTwo`), Theorem 5's finite convex-combination closure (`convex_classESHBar`, `finset_convex_comb_mem_classESHBar`), and Theorem 6 (`IsInClassESHBar.bernardiOp`, `IsInClassESHBar.bernardiOp_nat`, `IsInClassESHBar.liberaLivingstonOp`), all extended cleanly to all $k, \lambda \in \mathbb{N}_0$.
- **Discrepancies refuted and repaired**: Five literal claims or proof steps in Section 2 fail as written because the Eq. (6) coefficient weights decay factorially to zero (`coeffWeightA_tendsto_zero`) and the extremal formulas in Theorem 4 omit alternating signs. Each literal failure is formally refuted under standard Lean axioms in [ErrataCounterexamples.lean](Papers/arxiv_2510_20710/ErrataCounterexamples.lean) (and documented in `## Formalization Notes` above), and each affected result is formalized in repaired form with joint non-vacuity witnesses (`nonvacuity_standing_hypotheses`, `tsum_convex_comb_nonvacuity`).

## Module Map

- [Papers/arxiv_2510_20710.lean](Papers/arxiv_2510_20710/): Root umbrella exporting all formalization modules.
- [Basic.lean](Papers/arxiv_2510_20710/Basic.lean): Normalized analytic error function $E_r \mathfrak{f}$ (`normErrorFunc`) linked to `Complex.erf`, harmonic classes $\mathcal{A}, \mathcal{S}, \mathcal{H}, \mathcal{SH}, \mathcal{SH}^0$, inclusion chain $\mathcal{S} \subset \mathcal{SH}^0 \subset \mathcal{SH} \subset \mathcal{H}$, the Al-Shaqsi–Darus operator $C_\lambda^k \mathcal{ERF}$ (`alShaqsiDarusErF`), and the starlike classes $\mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$ and $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$.
- [CoefficientWeights.lean](Papers/arxiv_2510_20710/CoefficientWeights.lean): Operator multipliers `erOpWeight`, coefficient weights `coeffWeightA` / `coeffWeightB`, asymptotic decay to zero (`coeffWeightA_tendsto_zero`), condition Eq. (6) (`CoeffSumLeTwo`), and Taylor coefficients of $C_\lambda^k \mathcal{ERF}$.
- [Sufficiency.lean](Papers/arxiv_2510_20710/Sufficiency.lean): Theorem 1 membership (`isInClassESH_of_coeffSumLeTwo`), Clunie–Sheil-Small / Jahangiri sufficiency for $\mathcal{SH}$ (`isInClassSH_of_deriv_coeff_sum_le_one`), and repaired Theorem 1 univalence/sense-preservingness for $C_\lambda^k \mathcal{ERF}$ (`alShaqsiDarusErF_isInClassSH_of_coeffSumLeTwo`).
- [Characterization.lean](Papers/arxiv_2510_20710/Characterization.lean): Theorem 2 necessary and sufficient coefficient characterization `isInClassESHBar_iff_coeffSumLeTwo`.
- [DistortionCovering.lean](Papers/arxiv_2510_20710/DistortionCovering.lean): Repaired Theorem 3 distortion bounds and Repaired Corollary 1 covering disks for $C_\lambda^k \mathcal{ERF}$ unconditionally and for weight-lower-bounded $f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ via invariance of domain.
- [BernardiOperator.lean](Papers/arxiv_2510_20710/BernardiOperator.lean): Generalized Bernardi–Libera–Livingston integral operator `bernardiOp`, complex path-integral identity `bernardiOp_eq_path_integral`, and Theorem 6 closure (`IsInClassESHBar.bernardiOp`).
- [ExtremalFunctions.lean](Papers/arxiv_2510_20710/ExtremalFunctions.lean): Repaired alternating-sign extremal functions `extremalH` and `extremalG` and membership in $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$.
- [ExtremalRepresentation.lean](Papers/arxiv_2510_20710/ExtremalRepresentation.lean): Repaired Theorem 4(a) convergent extremal representation `isInClassESHBar_iff_hasSum_extremal`.
- [ExtremePoints.lean](Papers/arxiv_2510_20710/ExtremePoints.lean): Repaired Theorem 4(b) extreme-point characterization `extremePoints_classESHBarOnBall` on $\mathbb{U}$.
- [Convexity.lean](Papers/arxiv_2510_20710/Convexity.lean): Theorem 5 convexity (`convex_classESHBar`, `convex_classESHBarOnBall`, `finset_convex_comb_mem_classESHBar`) and convergent countable convex-combination closure (`tsum_convex_comb_mem_classESHBar`, `tsum_convex_comb_nonvacuity`).
- [ErrataCounterexamples.lean](Papers/arxiv_2510_20710/ErrataCounterexamples.lean): Counterexamples for all five documented discrepancies and the joint non-vacuity witness `nonvacuity_standing_hypotheses`.

## Source Correspondence

| Source Location (`SA_SY_2023_Harmonik.tex`) | Mathematical Content | Formalized Declarations |
|---|---|---|
| Section 1 (`L58–130`, Eqs. (1)–(3)) | $\mathcal{A}, \mathcal{S}$, Hadamard product, $E_r \mathfrak{f}(z) = \frac{\sqrt{\pi z}}{2}\mathrm{erf}(\sqrt{z})$, $\mathcal{H}, \mathcal{SH}, \mathcal{SH}^0$, $C_\lambda^k$ | `normErrorFunc`, `sqrt_pi_mul_cpow_half_erf_eq_normErrorFunc`, `IsInClassA`, `IsInClassS`, `IsInClassH`, `IsInClassSH`, `IsInClassSH0`, `IsInClassS.isInClassSH0`, `alShaqsiDarusOp` |
| Section 1 (`L131–157`, Eqs. (4)–(5)) | $C_\lambda^k \mathcal{ERF}$, $\mathcal{E}S_{\mathcal{H}}(k, \lambda, \gamma)$, alternating form Eq. (5), $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ | `alShaqsiDarusErF`, `harmonicStarlikeRatio`, `IsInClassESH`, `HasAlternatingForm`, `IsInClassESHBar` |
| Theorem 1 & Eq. (6) (`L164–273`) | Condition Eq. (6), membership in $\mathcal{E}S_{\mathcal{H}}$, operator univalence repair, and counterexamples for $f$ | `CoeffSumLeTwo`, `isInClassESH_of_coeffSumLeTwo`, `alShaqsiDarusErF_isInClassSH_of_coeffSumLeTwo`, `erratum1_concrete_counterexample`, `not_theorem1_univalent_sensePreserving` |
| Theorem 2 & Eqs. (7)–(8) (`L278–311`) | $f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma) \iff$ Eq. (6) | `isInClassESHBar_iff_coeffSumLeTwo` |
| Theorem 3 (`L315–372`) | Distortion bounds (operator + weight-bounded repairs; unconditioned counterexamples) | `distortion_alShaqsiDarusErF_upper`, `distortion_alShaqsiDarusErF_lower`, `distortion_upper_of_weight_ge_two`, `distortion_lower_of_weight_ge_two`, `unbounded_norm_on_classESHBar`, `not_theorem3_upper_distortion`, `not_theorem3_lower_distortion` |
| Corollary 1 (`L374–384`) | Covering disks (operator + univalent weight-bounded repairs; concrete counterexample) | `covering_alShaqsiDarusErF`, `covering_alShaqsiDarusErF_of_pos`, `covering_of_injOn_of_weight_ge_two`, `not_corollary1_covering` |
| Theorem 4 (`L386–464`) | Repaired alternating extremal functions, convergent representation, extreme points, and counterexamples | `extremalH`, `extremalG`, `isInClassESHBar_iff_hasSum_extremal`, `extremePoints_classESHBarOnBall`, `not_hasAlternatingForm_literalPaperH_even`, `not_hasAlternatingForm_literalPaperG_even`, `divergent_extremal_comb` |
| Theorem 5 (`L466–469`) | Convexity, finite and convergent countable convex combinations, and divergence counterexample | `convex_classESHBar`, `convex_classESHBarOnBall`, `finset_convex_comb_mem_classESHBar`, `tsum_convex_comb_mem_classESHBar`, `tsum_convex_comb_nonvacuity`, `divergent_convex_comb` |
| Eq. (9) (`L470–510`, proof of Theorem 5) | Tail coefficient inequality for summands $f_i \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ | `coeffSumLeTwo_iff_tail` |
| Eq. (10) (`L512–523`) | Generalized Bernardi–Libera–Livingston integral operator $\mathfrak{F}_c$ | `bernardiOp`, `bernardiOp_eq_path_integral` |
| Theorem 6 (`L525–566`) | Closure of $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ under $\mathfrak{F}_c$ | `IsInClassESHBar.bernardiOp`, `IsInClassESHBar.bernardiOp_nat`, `IsInClassESHBar.liberaLivingstonOp` |
