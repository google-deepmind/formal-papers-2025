# Slicing Method for Nonlinear Integral Inequalities Related to Critical Nonlinear Wave Equations (`arXiv:2504.19107`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the nonlinear integral inequality lifespan theorem and
its critical-wave specialization from Takiko Sasaki, Kerun Shao, and Hiroyuki Takamura,
*Slicing method for nonlinear integral inequalities related to critical nonlinear wave equations*
(`arXiv:2504.19107`).

## Formalization Notes

All section, theorem, and equation references below refer to Takiko Sasaki, Kerun Shao, and
Hiroyuki Takamura, *Slicing method for nonlinear integral inequalities related to critical
nonlinear wave equations* (`arXiv:2504.19107`, published in *AIMS Mathematics* 10(7) (2025),
16796–16803, DOI: `10.3934/math.2025754`).

---

### 1. Missing positivity condition on the effective logarithmic exponent (Theorem 2.1, Eq. (1.2), Eq. (2.1))

#### Note

In Eq. (2.1), the upper bound on `T` contains the term

$$(A^{-1} D)^{\frac{p - 1}{x + z + 1 + (c - b)(p - 1)}},$$

and the concluding step of the proof of Theorem 2.1 deduces

$$\log T \le (A^{-1} D)^{\frac{p - 1}{x + z + 1 + (c - b)(p - 1)}}$$

from the negation of

$$\frac{A (\log T)^{c - b + \frac{x + z + 1}{p - 1}}}{D} > 1.$$

This inversion requires the effective exponent

$$E := x + z + 1 + (c - b)(p - 1)$$

to be strictly positive (`E > 0`), which is not implied by Eq. (1.2).
In fact, Eq. (1.2) allows both `E < 0` and `E = 0` (even when `z ≥ 0`), in which
cases global continuous solutions on `[R, ∞)` exist and no finite upper bound on `T` holds.

#### Formalized counterexamples (`Papers/arxiv_2504_19107/Counterexamples.lean`)

- **Negative exponent (`E = -3 < 0`) — `counterexample_neg_lifespanExponent`**:
  Take `a = 1`, `b = 2`, `c = 0`, `x = -2`, `y = -3`, `z = 0`, `p = 2`, `A = 1`, `B = 1`,
  `R = e`. All conditions of Eq. (1.2) and `z ≥ 0` hold, and the continuous function
  `H(t) = t / log t` satisfies Eq. (1.1) on `[e, T)` for arbitrarily large `T > e`
  (in particular, `T = e^5 > e^4 ≥ lifespanBound`).
- **Zero exponent (`E = 0`) — `counterexample_zero_lifespanExponent`**:
  Take `a = 1`, `b = 0`, `c = 0`, `x = -1`, `y = -3`, `z = 0`, `p = 2`, `A = 1`, `B = 1`,
  `R = e`. All conditions of Eq. (1.2) and `z ≥ 0` hold, `E = 0` (so the exponent
  denominator vanishes), and `H(t) = t` satisfies Eq. (1.1) on `[e, T)` for every `T > e`.

#### Amended statement

Adding the hypothesis `0 < x + z + 1 + (c - b) * (p - 1)` (together with `0 ≤ z` below) makes
Theorem 2.1 hold with the paper's exact `R_∞` and `D` (`slicing_lifespan_bound` in
`Papers/arxiv_2504_19107/Slicing.lean`). In the Remark 2.1 specialization
(`a = 1, b = 0, c = 1, x = -p, y = -p - 1, z = 1`), `E = 1 > 0` holds automatically.

---

### 2. Missing non-negativity condition `z ≥ 0` on the logarithmic weight exponent (Theorem 2.1, Eq. (1.2), Eq. (2.1))

#### Note

In the inductive step of the proof of Theorem 2.1, the lower bound
`H(r) ≥ A_j r^a (log r)^{-b_j} (log(r/R_j))^{c_j}` on `[R_j, T)` is substituted into the
integral inequality Eq. (1.1), whose weight is `(log(r/R))^z` (with the base radius `R ≤ R_j`).
Replacing `(log(r/R))^z` by `(log(r/R_j))^z` uses the inequality
`(log(r/R))^z ≥ (log(r/R_j))^z`, which holds for `z ≥ 0` (since `log(r/R) ≥ log(r/R_j) > 0`),
but reverses when `z < 0`. Assumption Eq. (1.2) does not assume `z ≥ 0` (indeed, the second
branch `c + (z + 1) / p` in `max{c + (z + 1)/(p - 1), c + (z + 1)/p}` is only larger when
`z < -1`).

Even when `E > 0` holds alongside all conditions in Eq. (1.2), Theorem 2.1 fails for `z < 0`.

#### Formalized counterexample (`Papers/arxiv_2504_19107/Counterexamples.lean`)

- **Negative weight exponent (`z = -1 < 0`, `E = 1/50000 > 0`) — `counterexample_neg_z`**:
  Take `a = 1`, `b = 0`, `c = 1 / 50000`, `x = 0`, `y = -3`, `z = -1`, `p = 2`, `B = 1`,
  `R = e`, `T = e^5`, and `A = D = 2^{c + 2} · 4 · c`. All conditions of Eq. (1.2)
  as well as `E = c > 0` hold, and the continuous function
  `H(t) = t * (A * (log (t / e))^c + (1 / 16) * log (t / e))` satisfies Eq. (1.1) on
  `[e, e^5)`, whereas `lifespanBound ≤ e^4 < e^5 = T`.

#### Amended statement

Adding `0 ≤ z` together with `0 < lifespanExponent b c x z p` yields the exact bound
Eq. (2.1) (`slicing_lifespan_bound` in `Papers/arxiv_2504_19107/Slicing.lean`).
In Remark 2.1, `z = 1 ≥ 0` holds automatically.

---

### 3. Proof note: product-index shift in `R_j` vs `R_∞` (proof of Theorem 2.1)

#### Note (no change to the theorem statement required)

In the proof, `\delta_j := 2^{-j}` (`j ∈ ℕ`) produces `R_{j+1} = R ∏_{k=0}^j (1 + 2^{-k})`,
whose limit is `2 R ∏_{k=1}^∞ (1 + 2^{-k}) = 2 R_∞` rather than `R_∞ = R ∏_{k=1}^∞ (1 + 2^{-k})`
(as stated in Theorem 2.1 and its proof). This affects only the proof, not the truth of the
amended Theorem 2.1: in `Papers/arxiv_2504_19107/Slicing.lean`, taking `δ_j = 2^{-(j+1)}` (so
`R_j ↑ R_∞` exactly) and using the sharper elementary lower bound
`∫_0^{a+W} e^{-v} (a + W - v)^α dv ≥ (1 - e^{-2a}) W^α` for `α ≥ 1` (since `c_{j+1} ≥ 1`
when `z ≥ 0` and `c ≥ 0`) yields `1 - e^{-2 log(1 + 2^{-(j+1)})} ≥ 2^{-(j+1)}`, recovering
the paper's exact `R_∞` and exact `D`.

## Source & Attribution

- **Title**: Slicing method for nonlinear integral inequalities related to critical nonlinear wave
  equations
- **Authors**: Takiko Sasaki, Kerun Shao, Hiroyuki Takamura
- **Copyright**: Copyright © 2025 Takiko Sasaki, Kerun Shao, Hiroyuki Takamura (retained under
  the source license)
- **Source**: <https://arxiv.org/abs/2504.19107> (`arXiv:2504.19107v2`; published in *AIMS
  Mathematics*, 10(7) (2025), 16796–16803, DOI: `10.3934/math.2025754`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided without warranties under the CC BY
  4.0 license (see Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are
  an AI-generated formalization adapted from the source preprint, translating its definitions,
  theorem statements, and proofs into Lean 4 and documenting two missing hypotheses with
  counterexamples. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope and Module Structure

The paper proves a single main theorem (Theorem 2.1) establishing an
explicit upper bound on the existence interval `[R, T)` for continuous solutions `H ∈ C([R, T))`
to a system of two nonlinear integral inequalities, together with its critical nonlinear wave
equation specialization (Remark 2.1). Section 1 introduces the problem, critical exponents
(`p_G(n)` and `p_S(n)`), and historical background, and Section 3 discusses open future
applications; the PDE reduction from the wave equation to the integral inequality is cited from
Shao–Takamura–Wang (2025) and is outside the proved content of this paper.

- Umbrella module: [`Papers/arxiv_2504_19107.lean`](Papers/arxiv_2504_19107/)
  (`Papers.arxiv_2504_19107`, declarations in `namespace Papers.arxiv_2504_19107`).
- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero
  `megatheorem`s, and zero open-conjecture assumptions.
- **Statement discrepancies**: Theorem 2.1 requires two hypotheses omitted from Eq. (1.2)
  (`0 ≤ z` and `0 < x + z + 1 + (c - b) * (p - 1)`), both of which hold automatically in Remark
  2.1. Full details and verified counterexamples are recorded in `## Formalization Notes`.

| Module | Source section (`arXiv:2504.19107`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2504_19107/Defs.lean) | Section 1 (Eq. (1.1), Eq. (1.2)) & Theorem 2.1 constants | `SatisfiesNII`, `ExponentCond`, `slicingProd`, `slicingRadius`, `slicingConstC`, `slicingConstD`, `lifespanExponent`, `lifespanBound`, `glasseyExponent`, `straussExponent`, `hasProd_slicingProd`, `one_lt_slicingProd`, `slicingProd_le_exp_one`, `slicingConstC_pos`, `slicingConstD_pos` |
| [`Slicing.lean`](Papers/arxiv_2504_19107/Slicing.lean) | Section 2 (Theorem 2.1, Remark 2.1) | `exp_weighted_rpow_integral_lower`, `integral_log_div_rpow_eq`, `integral_inv_mul_log_div_rpow`, `slicing_step`, `slicing_lifespan_bound`, `slicing_lifespan_bound_critical`, `exists_nontrivial_critical_solution` |
| [`Counterexamples.lean`](Papers/arxiv_2504_19107/Counterexamples.lean) | Section 2 (necessity of omitted hypotheses in Theorem 2.1) | `counterexample_neg_lifespanExponent`, `counterexample_zero_lifespanExponent`, `counterexample_neg_z` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2504_19107
```
