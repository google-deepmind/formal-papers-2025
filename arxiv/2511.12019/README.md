# Formalization of *On perturbation of Hilbert-Schmidt frames* (`arXiv:2511.12019v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization of:

> Jyoti and Lalit Kumar Vashisht, *On perturbation of Hilbert-Schmidt frames*, `arXiv:2511.12019v1`
> (`JyotiVashisht.tex`).

## Formalization Notes

See `## Formalization Notes` for Note 1 (`\label{exa2}`(b), `JyotiVashisht.tex:366`,
`arXiv:2511.12019v1`: $w_i = e^{c i}$ stated for $c \in \mathbb{R}$ rather than $c > 0$),
including compiling Lean 4 disproofs for all $c \le 0$ under standard Lean axioms and the sharp
amended theorems for $c > 0$.

Source file: `JyotiVashisht.tex`
(*On perturbation of Hilbert-Schmidt frames*, Jyoti and Lalit Kumar Vashisht, `arXiv:2511.12019v1`).

## Source & Attribution

- **Title**: *On perturbation of Hilbert-Schmidt frames*
- **Author(s)**: Jyoti, Lalit Kumar Vashisht
- **Copyright**: Copyright © 2025 Jyoti, Lalit Kumar Vashisht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12019 (`arXiv:2511.12019v1`); DOI: https://doi.org/10.1007/s40840-026-02104-7; Bulletin of the Malaysian Mathematical Sciences Society, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers & Generality

All definitions and theorems reside strictly in `namespace Papers.arxiv_2511_12019` and are
formulated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Scalar field: `[RCLike 𝕜]` (simultaneously covering $\mathbb{R}$ and $\mathbb{C}$).
- Domain space $\mathcal{H}$: arbitrary `[NormedAddCommGroup H] [InnerProductSpace 𝕜 H]` (neither
  separability, finite-dimensionality, nor completeness of `H` is needed for the frame stability
  theorems).
- Reference space $\mathcal{K}$ and Hilbert–Schmidt class $\mathcal{C}_2(\mathcal{K})$:
  `TauCeti.HilbertSchmidtOp 𝕜 K K` for arbitrary `[NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]`,
  equipped with its trace inner product, Hilbert–Schmidt norm, basis series expansion, and rank-one
  operators `TauCeti.HilbertSchmidtOp.rankOne` from
  `PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt`.
- Frame and weaving predicates: `InnerProductSpace.IsGFrameWithBounds`, `InnerProductSpace.IsGFrame`,
  `InnerProductSpace.IsParsevalGFrame`, `InnerProductSpace.IsGBesselWithBound`, and
  `InnerProductSpace.IsGBessel` from `PaperLib.Analysis.GeneralizedFrame.Defs`, and
  `InnerProductSpace.weaveFamily` from `PaperLib.Analysis.InnerProductSpace.WeavingFrame`, over
  arbitrary index types `ι : Type*`.
- Sequence-space examples: `ℓ²(ℕ+, 𝕜)` (`lp (fun _ : ℕ+ ↦ 𝕜) 2`) with canonical orthonormal
  basis `pnatL2Basis 𝕜 : HilbertBasis ℕ+ 𝕜 ℓ²(ℕ+, 𝕜)`, matching the paper's positive-integer
  indexing $\mathbb{N} = \{1, 2, 3, \dots\}$ and Riemann zeta values `riemannZeta`.

## Module Structure & Source Correspondence

All paper-local declarations live in `namespace Papers.arxiv_2511_12019`:

- `Papers/arxiv_2511_12019.lean`: top-level umbrella module.
- `Papers/arxiv_2511_12019/Defs.lean`:
  - Section 1.3: operator-family weaving `hsWeaving` (abbreviation for
    `InnerProductSpace.weaveFamily`), rank-one coordinate operators `rankOneCoordCLM`,
    `pnatL2Basis` (with explicit coordinate formula `pnatL2Basis_apply`), Cauchy–Schwarz series
    bounds, and weaving energy perturbation lemmas (`tsum_hsWeaving_sub_eq_finset`,
    `abs_tsum_hsWeaving_sub_le`, `isGFrameWithBounds_of_tsum_sub_le`).
- `Papers/arxiv_2511_12019/FinitePerturbation.lean`:
  - `\label{thm1}` (lines 122–169): `abs_tsum_hsWeaving_sub_le_of_ncard_le`,
    `isGFrameWithBounds_hsWeaving_of_ncard_le` (multiplicative form valid for all `N : ℕ`
    including `N = 0`), and `isGFrameWithBounds_hsWeaving_of_lt_div` (fractional form guarded by
    `0 < N`).
  - Unlabelled $N = 3$ example (lines 177–183): `two_mul_three_mul_tenth_mul_sqrt_two_lt_one`,
    `isGFrameWithBounds_hsWeaving_ncard_le_three`, `isGFrame_hsWeaving_ncard_le_three`.
  - `\label{thm2}` (lines 186–234): `isGFrameWithBounds_hsWeaving_quadratic`.
  - `\label{th4}` (lines 237–276): `isGFrameWithBounds_hsWeaving_of_subset_finset_norm_sub_sq_le`
    (localized to subsets of `σ`) and `isGFrameWithBounds_hsWeaving_of_finset_norm_sub_sq_le`
    (global finite-subset hypothesis).
  - Infinite-dimensional `ℓ²(ℕ+, 𝕜)` joint non-vacuity and non-Bessel witnesses:
    `exists_pnat_finitePerturbation_joint_witness`, `not_isGBessel_pnatNonBesselFam`, and
    `isGFrameWithBounds_hsWeaving_pnatNonBesselFam`.
- `Papers/arxiv_2511_12019/InfinitePerturbation.lean`:
  - `\label{thm3}` (lines 284–322): `isGFrameWithBounds_hsWeaving_of_weighted_opNorm`.
  - `\label{exa2}` (lines 326–378): `shiftedRankOneFrame`, `isGFrameWithBounds_shiftedRankOneFrame`,
    `isGBesselWithBound_add_of_weighted_opNorm`, polynomial decay (`1 / 2 < p`) connected to
    `(riemannZeta ((2 * p : ℝ) : ℂ)).re`, compiling counterexamples for $c \le 0$ in part `(b)`,
    sharp repaired exponential-decay theorems for `0 < c`, and infinite-subset non-vacuity
    witnesses `exists_nonvacuous_hsWeaving_shiftedRankOneFrame_rpow` and
    `exists_nonvacuous_hsWeaving_shiftedRankOneFrame_exp`.
- `Papers/arxiv_2511_12019/ParsevalWeaving.lean`:
  - `\label{th5}` (lines 383–428): `summable_inner_of_isGBesselWithBound` and
    `isGFrameWithBounds_hsWeaving_of_isParsevalGFrame`.
  - `\label{th5exa}` (lines 431–470): `diagRankOneFrame`, `perturbedDiagRankOneFrame`,
    `isParsevalGFrame_diagRankOneFrame`, `isParsevalGFrame_perturbedDiagRankOneFrame`,
    `re_tsum_inner_perturbedDiagRankOneFrame_diagRankOneFrame`,
    `isGFrameWithBounds_hsWeaving_perturbedDiagRankOneFrame` with exact `(4 / 5, 6 / 5)` bounds,
    and infinite-subset non-vacuity/distinctness witness
    `exists_nonvacuous_hsWeaving_perturbedDiagRankOneFrame`.

## Formalization note 1 — Missing Positivity Hypothesis $c > 0$ in Example `\label{exa2}`(b)

1. **Exact source location**:
   `JyotiVashisht.tex`, Example `\label{exa2}`(b),
   lines 366–376 (`arXiv:2511.12019v1`):
   > Let weights be $w_i = e^{c i}, c \in \mathbb{R}$. Then, the perturbations satisfy
   > $\|F_i - G_i\| \leq \frac{\epsilon}{e^{c i}}$, and
   > $\sum_{i \in \mathbb{N}} \frac{1}{w_i^2} = \sum_{i \in \mathbb{N}} e^{-2 c i} = \frac{e^{-2 c}}{1 - e^{-2 c}} < \infty.$
   > As done in part $(a)$, $\{F_i\}_{i \in \mathbb{N}}$ is an HS-Bessel sequence with bound
   > $B_F = 2\big(B_G + \frac{\epsilon^2 e^{-2 c}}{1 - e^{-2 c}}\big)$ ...

   (Note that the introductory prose at line 324 refers to exponential decay $e^{-c i}$, confirming
   that $c > 0$ was intended rather than $c \in \mathbb{R}$.)

2. **Mathematical counterexample**:
   In the paper's convention $\mathbb{N} = \mathbb{N}_+ = \{1, 2, 3, \dots\}$, take any $c \le 0$
   and any $\epsilon > 0$:
   - Since $c i \le 0$ for every $i \in \mathbb{N}_+$, we have $e^{c i} \le 1$ and therefore
     $\frac{1}{w_i^2} = e^{-2 c i} \ge 1$, so the series $\sum_{i \in \mathbb{N}_+} \frac{1}{w_i^2}$
     diverges (and at $c = 0$, the formula $\frac{e^{-2c}}{1 - e^{-2c}}$ divides by zero; for
     $c < 0$, $\frac{e^{-2c}}{1 - e^{-2c}} < 0$).
   - Define $E_i : \ell^2(\mathbb{N}_+, \mathbb{K}) \to \mathcal{C}_2(\ell^2(\mathbb{N}_+, \mathbb{K}))$
     by $E_i(x) = \frac{\epsilon}{e^{c i}} \langle x, e_1 \rangle (e_{i+1} \otimes e_{i+1})$.
     Then $\|E_i\| = \frac{\epsilon}{e^{c i}}$ holds for every $i \in \mathbb{N}_+$, so all stated
     hypotheses on $F_i = G_i + E_i$ hold. Yet at $x = e_1$, for every $i \ge 3$ we have
     $G_i(e_1) = \langle e_1, e_{i-1} \rangle (e_i \otimes e_i) = 0$ and thus
     $\|F_i(e_1)\|_2 = \|E_i(e_1)\|_2 = \frac{\epsilon}{e^{c i}} \ge \epsilon > 0$. Consequently
     $\sum_{i \in \mathbb{N}_+} \|F_i(e_1)\|_2^2 = \infty$, so $\{F_i\}_{i \in \mathbb{N}_+}$ is
     not an HS-Bessel sequence for any bound $B_F$, and for $\sigma = \mathbb{N}_+$ the weaving
     $H = F$ is not an HS-frame for any $\epsilon > 0$.

3. **Compiling Lean 4 disproofs under standard Lean axioms** (`Papers/arxiv_2511_12019/InfinitePerturbation.lean`):
   - `Papers.arxiv_2511_12019.not_summable_one_div_exp_sq_of_nonpos`: proves that for
     every `c ≤ 0`, `¬ Summable fun i : ℕ+ ↦ 1 / (Real.exp (c * (i : ℝ))) ^ 2`.
   - `Papers.arxiv_2511_12019.summable_one_div_exp_sq_iff`: proves the exact
     characterization `Summable (fun i : ℕ+ ↦ 1 / (Real.exp (c * (i : ℝ))) ^ 2) ↔ 0 < c`.
   - `Papers.arxiv_2511_12019.exists_exp_perturbation_not_isGBessel_and_not_isGFrame_of_nonpos`:
     proves that for every `[RCLike 𝕜]`, `c ≤ 0`, and `0 < ε`, there exists a bounded operator
     family `E` on `ℓ²(ℕ+, 𝕜)` satisfying `∀ i : ℕ+, ‖E i‖ ≤ ε / Real.exp (c * (i : ℝ))` such that
     `¬ IsGBessel (shiftedRankOneFrame 𝕜 + E)` and
     `¬ IsGFrame (hsWeaving (shiftedRankOneFrame 𝕜 + E) (shiftedRankOneFrame 𝕜) Set.univ)`.

4. **Sharp amended theorems** (`Papers/arxiv_2511_12019/InfinitePerturbation.lean`):
   Under the sharp hypothesis `0 < c`:
   - `Papers.arxiv_2511_12019.tsum_one_div_exp_sq`: proves
     `(∑' i : ℕ+, 1 / (Real.exp (c * (i : ℝ))) ^ 2) = Real.exp (-2 * c) / (1 - Real.exp (-2 * c))`.
   - `Papers.arxiv_2511_12019.isGBesselWithBound_shiftedRankOneFrame_add_exp`: proves
     `IsGBesselWithBound (shiftedRankOneFrame 𝕜 + E) (2 * (2 + ε ^ 2 * Real.exp (-2 * c) / (1 - Real.exp (-2 * c))))`.
   - `Papers.arxiv_2511_12019.exists_pos_eps_exp_decay` and
     `Papers.arxiv_2511_12019.isGFrameWithBounds_hsWeaving_shiftedRankOneFrame_exp`:
     prove existence of a positive threshold `ε > 0` and full weaving frame stability for every
     `σ : Set ℕ+`.
   - `Papers.arxiv_2511_12019.exists_nonvacuous_hsWeaving_shiftedRankOneFrame_exp`:
     provides a non-vacuous infinite-subset weaving witness for every `0 < c`.
