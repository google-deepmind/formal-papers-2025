module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Natalya Ter-Saakov,
   Doron Zeilberger, "Cutting 4 by $n$ grids into two congruent pieces", arXiv:2510.16153 (v2),
   https://arxiv.org/abs/2510.16153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16153.Defs
public import Papers.arxiv_2510_16153.CongruenceClassification
public import Papers.arxiv_2510_16153.CongruentCutReduction
public import Papers.arxiv_2510_16153.BenchmarkCuts
public import Papers.arxiv_2510_16153.SmallGridCounts
public import Papers.arxiv_2510_16153.TransferAutomaton
public import Papers.arxiv_2510_16153.WalkReconstruction
public import Papers.arxiv_2510_16153.WalkBijection
public import Papers.arxiv_2510_16153.TransferAutomatonV2
public import Papers.arxiv_2510_16153.TransferDenominator
public import Papers.arxiv_2510_16153.CanonicalBijection
public import Papers.arxiv_2510_16153.GeneratingFunction
public import Papers.arxiv_2510_16153.Asymptotics
public import Papers.arxiv_2510_16153.Delahaye3x2n
public import Papers.arxiv_2510_16153.Delahaye3x2nEnumeration

/-!
# Cutting 4 by $n$ Grids into Two Congruent Pieces (`arXiv:2510.16153v2`)

Lean 4 formalization of Robert Dougherty-Bliss, Natalya Ter-Saakov, and Doron Zeilberger,
*Cutting 4 by $n$ grids into two congruent pieces* (`arXiv:2510.16153v2`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview of modules
- `Papers.arxiv_2510_16153.Defs`: grid cuts on `Combinatorics.Grid.rectGridGraph`, planar lattice
  congruence on `Combinatorics.Grid.gridGraphZ2` and Euclidean rigid motions, symmetry quotients,
  Graham matrices (`IsGrahamMatrix`), and baseline $4 \times n$ stipulations.
- `Papers.arxiv_2510_16153.CongruenceClassification`: $2$-to-$1$ complement fiber, classification
  of `Aut(rectGridGraph m n)`, planar boundary-crossing lemma, and symmetry orbit counts.
- `Papers.arxiv_2510_16153.CongruentCutReduction`: proof that every congruent connected grid cut
  of a $4 \times n$ rectangle arises from a $4 \times n$ Graham matrix
  (`isCongruentGridCut_four_iff_exists_grahamMatrix`).
- `Papers.arxiv_2510_16153.BenchmarkCuts`: explicit verification of all $12$ displayed
  $4 \times 6$ grid cuts from the introduction (`paperExample4x6Cut1` through
  `paperExample4x6Cut12`).
- `Papers.arxiv_2510_16153.SmallGridCounts`: decidable grid connectivity and exact small-$n$
  counts (`grahamMatrixCount 4 4 = 44`, `grahamCutCount 4 4 = 22`, `stipulatedGrahamCount 4 = 14`,
  `grahamRectSymCutCount 4 = 12`, `grahamGridAutCutCount 4 = 6`).
- `Papers.arxiv_2510_16153.TransferAutomaton`, `WalkReconstruction`, `WalkBijection`: $9$-state
  automaton bijection `stipulatedGrahamCount n = fsmWalkCount n` used as an intermediate stepping
  stone for the `v2` $15$-state bijection.
- `Papers.arxiv_2510_16153.TransferAutomatonV2`: canonical `v2` stipulations
  (`IsCanonicalGraham4`), $15$-state finite state machine (`fsm.pdf`, `fsm-small.pdf`,
  `legend.pdf`), $15 \times 15$ transfer matrix, walk count `fsm15WalkCount`, and `proj9`.
- `Papers.arxiv_2510_16153.TransferDenominator`: minimal degree-$9$ denominator LCM
  $(x - 1)^3(x^2 - x + 1)(x^2 + 3x - 1)(x^2 + 2x - 1)$ of $(I - xM)^{-1}$ over $\mathbb{Q}[x]$.
- `Papers.arxiv_2510_16153.CanonicalBijection`: exact bijection
  `rectSymCongruentCutCount 4 n = fsm15WalkCount n`, square-symmetry identification
  `gridAutCongruentCutCount_four_eq_fsm15WalkCount_sub`, benchmark cut canonical checks, and
  $4 \times 8$ / $4 \times 12$ prose-vs-automaton witnesses (`proseTie8_1`, `proseTie8_2`,
  `walk12FsmSmall`).
- `Papers.arxiv_2510_16153.GeneratingFunction`: degree-$11$ linear recurrence, rational ordinary
  generating functions in `PowerSeries ℚ` for `fsm15WalkCount` and `fsm15SubCount`, and exact
  match with all $30$ OEIS terms `oeisFirst30`.
- `Papers.arxiv_2510_16153.Asymptotics`: exact `v2` partial fraction decomposition over
  $\mathbb{R}$, analytic convergence (`HasSum`) on $|x| < z$, numerical enclosures, and asymptotic
  expansion at $z = \sqrt{2\sqrt{13}-6}/2$.
- `Papers.arxiv_2510_16153.Delahaye3x2n`, `Delahaye3x2nEnumeration`: impossibility for
  $3 \times (2k+1)$, Delahaye's $3 \times 2n$ formula `2 ^ (n + 1) - n - 1`, and exact $4 \times n$
  congruent cut-count generating function identities
  (`gfDenominatorPoly_mul_gridAutCongruentSeries`, `gridAutCongruentCutCount_four_eq_oeisFirst30`,
  `gfDenominatorPoly_mul_rectSymCongruentSeries`).

## Main declarations
- `Papers.arxiv_2510_16153.gfDenominatorPoly_mul_gridAutCongruentSeries`: exact `v2` rational
  generating function identity for `gridAutCongruentCutCount 4 n` in `PowerSeries ℚ`.
- `Papers.arxiv_2510_16153.gridAutCongruentCutCount_four_eq_oeisFirst30`: exact verification of
  the first $30$ OEIS terms $c_1, \dots, c_{30}$.
- `Papers.arxiv_2510_16153.hasSum_gridAutCongruentCutCount`: analytic series convergence on
  $|x| < z$.
- `Papers.arxiv_2510_16153.gridAutCongruentCutCount_asymptotic_tendsto`: exact asymptotic formula
  $\lim_{n \to \infty} c_n / (c_- (-z)^{-n} + c_+ z^{-n}) = 1$.
- `Papers.arxiv_2510_16153.hasSum_rectSymCongruentCutCount`,
  `Papers.arxiv_2510_16153.rectSymCongruentCutCount_asymptotic_tendsto`: analytic convergence and
  asymptotic formula for `rectSymCongruentCutCount 4 n` (`fsm15WalkCount n`).
- `Papers.arxiv_2510_16153.rectSymCongruentCutCount_three_even`: Delahaye's $3 \times 2n$ formula
  `2 ^ (n + 1) - n - 1` for $n \ge 1$.
-/

public section

namespace Papers.arxiv_2510_16153

open Filter Topology

/-- **Main Theorem (Analytic Convergence)**: for every real $x$ with $|x| < z$, where
$z = \sqrt{2\sqrt{13} - 6} / 2$, the series $\sum_{n=0}^{\infty} c_n x^n$ for
$c_n = \mathrm{gridAutCongruentCutCount}\,4\,n$ converges to the `v2` rational generating function
evaluated at $x$. -/
theorem hasSum_gridAutCongruentCutCount (x : ℝ) (hx : |x| < dominantPoleZ) :
    HasSum (fun n : ℕ ↦ (gridAutCongruentCutCount 4 n : ℝ) * x ^ n)
      ((gfNumeratorPoly.map (algebraMap ℚ ℝ)).eval x /
        (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x) := by
  simpa only [gridAutCongruentCutCount_four_eq_fsm15SubCount] using hasSum_fsm15SubCount x hx

/-- **Main Theorem (Asymptotic Expansion)**: as $n \to \infty$, the sequence
$c_n = \mathrm{gridAutCongruentCutCount}\,4\,n$ satisfies
$$\lim_{n \to \infty} \frac{c_n}{c_- (-z)^{-n} + c_+ z^{-n}} = 1,$$
where $z = \sqrt{2\sqrt{13} - 6} / 2 \approx 0.55025052$ and
$c_+ \approx 1.78631$, $c_- / c_+ \approx 0.08417$. -/
theorem gridAutCongruentCutCount_asymptotic_tendsto :
    Tendsto (fun n : ℕ ↦
      (gridAutCongruentCutCount 4 n : ℝ) /
        (asymptoticCoeffMinus * (-dominantPoleZ)⁻¹ ^ n +
          asymptoticCoeffPlus * dominantPoleZ⁻¹ ^ n))
      atTop (nhds 1) := by
  simpa only [gridAutCongruentCutCount_four_eq_fsm15SubCount] using
    fsm15SubCount_asymptotic_tendsto

/-- **Analytic Convergence (Rectangle Dihedral Symmetry Classes)**: for every real $x$ with
$|x| < z$, the series for `rectSymCongruentCutCount 4 n` (`fsm15WalkCount n`) converges to
`fsm15NumeratorPoly / gfDenominatorPoly` evaluated at $x$. -/
theorem hasSum_rectSymCongruentCutCount (x : ℝ) (hx : |x| < dominantPoleZ) :
    HasSum (fun n : ℕ ↦ (rectSymCongruentCutCount 4 n : ℝ) * x ^ n)
      ((fsm15NumeratorPoly.map (algebraMap ℚ ℝ)).eval x /
        (gfDenominatorPoly.map (algebraMap ℚ ℝ)).eval x) := by
  simpa only [rectSymCongruentCutCount_four_eq_fsm15WalkCount] using hasSum_fsm15WalkCount x hx

/-- **Asymptotic Expansion (Rectangle Dihedral Symmetry Classes)**: as $n \to \infty$,
`rectSymCongruentCutCount 4 n` has the same leading asymptotic ratio limit $1$. -/
theorem rectSymCongruentCutCount_asymptotic_tendsto :
    Tendsto (fun n : ℕ ↦
      (rectSymCongruentCutCount 4 n : ℝ) /
        (asymptoticCoeffMinus * (-dominantPoleZ)⁻¹ ^ n +
          asymptoticCoeffPlus * dominantPoleZ⁻¹ ^ n))
      atTop (nhds 1) := by
  simpa only [rectSymCongruentCutCount_four_eq_fsm15WalkCount] using
    fsm15WalkCount_asymptotic_tendsto

end Papers.arxiv_2510_16153
