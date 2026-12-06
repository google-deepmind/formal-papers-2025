module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Fredes, Jean-François Marckert, "A
   combinatorial perspective on the Kemeny constant and more", arXiv:2510.26207,
   https://arxiv.org/abs/2510.26207. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26207.AnalyticRadius

import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Functional Kemeny Identity, Coefficient Extraction, and Kemeny's Theorem (`arXiv:2510.26207`)

Formalizes the functional Kemeny identity, analytic continuation beyond the unit disc, the
convergence-radius dichotomy for deterministic vs. non-deterministic chains, Taylor coefficient
extraction, moment integrability, and Kemeny's constancy theorem (both in weighted-sum form and
for arbitrary independent realizations) from Luis Fredes and Jean-François Marckert,
*A combinatorial perspective on the Kemeny constant and more*
(`Main.tex`):

1. **Functional Kemeny identity and shifted extension**: proves $\mathbf{K}_u^{\ge 0}(x) =
\mathbf{K}^{\ge 0}(x)$
   on $B(0, 1)$, extends it to convergence discs $B(0, R)$ and $\overline{B}(0, R_0)$, and deduces
   $\mathbf{K}_u^{\ge t}(x) = x^t \mathbf{K}^{\ge 0}(x)$ for all $t \in \mathbb{N}$.
2. **Deterministic chains and convergence-radius dichotomy (`\label{rem:warning}`, Footnote 2)**:
   characterizes entire first-return PGFs (and finite support) via `IsDeterministicMatrix`, with
   an explicit `Fin 2` non-entire witness having $\mathbf{K}^{\ge 0} = 1$.
3. **Coefficient extraction and moment identities
   (`\label{eq:geid}`–`\label{eq:geid3}`)**: defines `kemenyCoeff`, identifies
   $(s!)^{-1}\pi_v^{(s)}(0)$ with `minorDetPoly` coefficients, expands `kemenySeries` as a formal
   power series on $B(0, R_{\mathrm{open}})$, proves integrability of `hittingLaw`, and establishes
   the repaired `\label{eq:geid3}` identity.
4. **Kemeny's constancy theorem and Corollary 1.3**: deduces constancy of
   $Q^{\ge t}(u)$ and $\mathbb{E}_u[\tau_X^{\ge t}]$, proves the general `(HasLaw, IndepFun)`
   expectation formula, and derives $Q^{\ge t}(u) = \mathbf{Z} t + Q^{\ge 0}(u)$ via Kac's formula.

## Main declarations

* `kemenySeries_zero_eq_kemenyPoly_of_norm_lt_one`,
  `kemenySeries_zero_eq_kemenyPoly`,
  `kemenySeries_zero_eq_kemenyPoly_hittingOpenRadius`,
  `kemenySeries_zero_eq_kemenyPoly_hittingClosedRadius`,
  `kemenySeries_zero_eq_div`,
  `kemenySeries_zero_eq_of_mem_closedBall`,
  `kemenySeries_eq_pow_mul_kemenyPoly`,
  `kemenySeries_eq_pow_mul_kemenyPoly_hittingOpenRadius`,
  `kemenySeries_eq_pow_mul_kemenyPoly_hittingClosedRadius`,
  `kemenySeries_eq_of_mem_closedBall`
* `IsDeterministicMatrix`,
  `isDeterministicMatrix_iff_zero_or_one`,
  `forall_hittingLaw_one_finite_support_iff_isDeterministicMatrix`,
  `forall_summable_hittingLaw_one_iff_isDeterministicMatrix`,
  `exists_fin_two_kemenyPoly_entire_not_summable_hittingLaw`
* `kemenyCoeff`, `minorDetPoly_coeff_eq_zero_of_card_le`,
  `minorDetPoly_coeff_eq_iteratedDeriv`,
  `hasFPowerSeriesOnBall_kemenySeries`,
  `kemenyCoeff_eq_kemenyPoly_coeff`,
  `kemenyCoeff_eq_const`,
  `kemenyCoeff_eq_zero_of_add_card_le`,
  `kemenyCoeff_zero_eq_zero_of_card_le`,
  `integrable_natCast_hittingLaw`,
  `meanHittingTimeReal_eq_tsum`,
  `sum_mul_kemenyCoeff_one_eq_range`,
  `sum_mul_kemenyCoeff_one_eq`
* `kemenyWeightedSum_one_eq_const`,
  `stationaryHittingMean_one_eq_const`,
  `integrable_hittingTimeGeNat_prod_stationary`,
  `integral_hittingTimeGeNat_prod_stationary_eq`,
  `integrable_hittingAfter_indep_stationary`,
  `integral_hittingAfter_indep_stationary_eq`,
  `stationaryHittingMean_one_eq_one_add_zero`,
  `kemenyWeightedSum_eq_mul_add_zero`,
  `stationaryHittingMean_eq_add_zero`,
  `kemenyWeightedSum_eq_const`,
  `stationaryHittingMean_eq_const`,
  `integral_hittingAfter_indep_stationary_eq_const`

## Source correspondence

Corresponds to `Main.tex` (lines 316–458):
* Theorem `\label{theo:laK}`, Corollary `\label{cor:gen}`, `\label{eq:imp}`:
  `kemenySeries_zero_eq_*`, `kemenySeries_eq_*`.
* Remark `\label{rem:warning}` and Footnote 2: `IsDeterministicMatrix`,
  `forall_hittingLaw_one_finite_support_iff_isDeterministicMatrix`,
  `forall_summable_hittingLaw_one_iff_isDeterministicMatrix`,
  `exists_fin_two_kemenyPoly_entire_not_summable_hittingLaw`.
* Equations `\label{eq:qfgrfyk}` and `\label{eq:geid}`–`\label{eq:geid3}`:
  `kemenyCoeff`, `minorDetPoly_coeff_eq_iteratedDeriv`, `hasFPowerSeriesOnBall_kemenySeries`,
  `kemenyCoeff_eq_kemenyPoly_coeff`, `kemenyCoeff_eq_zero_of_add_card_le`,
  `kemenyCoeff_zero_eq_zero_of_card_le`, `integrable_natCast_hittingLaw`,
  `meanHittingTimeReal_eq_tsum`, `sum_mul_kemenyCoeff_one_eq`.
* Proposition `\label{pro:Kem}` and Corollary (lines 333–350):
  `kemenyWeightedSum_one_eq_const`, `stationaryHittingMean_one_eq_const`,
  `integrable_hittingAfter_indep_stationary`, `integral_hittingAfter_indep_stationary_eq`,
  `stationaryHittingMean_one_eq_one_add_zero`, `kemenyWeightedSum_eq_mul_add_zero`,
  `kemenyWeightedSum_eq_const`, `stationaryHittingMean_eq_const`,
  `integral_hittingAfter_indep_stationary_eq_const`.

## Formalization Notes

* In `\label{theo:laK}` (lines 375–380), the domain radius is written $\bar{B}(0, R_t)$ rather
  than $\bar{B}(0, R_0)$, and $\mathbf{K}^{\ge 0}(x)$ is described as having degree $|V| - 1$,
  whereas in general $\deg \mathbf{K}^{\ge 0} \le |V| - 1$ with equality iff $\det \mathsf{M} \ne 0$
  (`natDegree_kemenyPoly_le`, `natDegree_kemenyPoly_eq_iff`).
* In `\label{eq:geid3}` (line 454), the first term $\mathbb{E}_u(\tau_X^{\ge 1})$ omits the
  partition-sum factor $\mathbf{Z} = \sum_{v \in V} \pi_v$ (`detPartitionSum M`), since
  $\sum_{s=0}^{|V|-1} \pi_v^{(s)}(0)/s! = \pi_v(1) = \pi_v = \mathbf{Z}\rho_v$; the corrected
  identity has first term $\mathbf{Z} \cdot \mathbb{E}_u(\tau_X^{\ge 1}) = Q^{\ge 1}(u)$
  (`sum_mul_kemenyCoeff_one_eq`).
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2510_26207

/-! ### 1. Functional Kemeny identity and shifted extension -/

section FunctionalKemenyIdentity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isStochasticMatrix_pow {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (n : ℕ) :
    IsStochasticMatrix (M ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isStochasticMatrix_one
  | succ n ih => rw [pow_succ]; exact ih.mul hM

private lemma analyticOnNhd_aeval_polynomial (p : Polynomial ℝ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ Polynomial.aeval z p) Set.univ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun z : ℂ ↦ Polynomial.aeval z (p + q)) =
        (fun z : ℂ ↦ Polynomial.aeval z p) + fun z : ℂ ↦ Polynomial.aeval z q :=
      funext fun z ↦ map_add _ _ _
    rw [heq]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.aeval_monomial]
    exact analyticOnNhd_const.mul (analyticOnNhd_id.pow n)

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Functional Kemeny identity on the open unit disc `Metric.ball (0 : ℂ) 1`:
`kemenySeries hM 0 u x = Polynomial.aeval x (kemenyPoly M)`. -/
theorem kemenySeries_zero_eq_kemenyPoly_of_norm_lt_one {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    kemenySeries hM 0 u x = Polynomial.aeval x (kemenyPoly M) := by
  have : Nonempty V := ⟨u⟩
  have hx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hx1 : x ≠ 1 := fun h ↦ by simp [h] at hx_lt
  have hmulVec : (1 - x • M.map Complex.ofReal) *ᵥ (1 : V → ℂ) = (1 - x) • (1 : V → ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.map_apply, mul_one]
    rw [← Complex.ofReal_sum, hM.row_sum i, Complex.ofReal_one, mul_one]
  have hunit : IsUnit (1 - x • M.map Complex.ofReal) := isUnit_one_sub_smul_complex hM hx
  have hinv_mul : (1 - x • M.map Complex.ofReal)⁻¹ * (1 - x • M.map Complex.ofReal) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hinvVec : (1 - x • M.map Complex.ofReal)⁻¹ *ᵥ ((1 - x) • (1 : V → ℂ)) =
      (1 : V → ℂ) := by
    rw [← hmulVec, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  have hsum_inv : ∑ v : V, ((1 - x • M.map Complex.ofReal)⁻¹) u v = (1 - x)⁻¹ := by
    have hu := congrFun hinvVec u
    rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      at hu
    have hu' : (1 - x) * ∑ v : V, ((1 - x • M.map Complex.ofReal)⁻¹) u v = 1 := by
      simpa only [Pi.one_apply, mul_one] using hu
    exact eq_inv_of_mul_eq_one_right hu'
  have hdet0 : (1 - x • M.map Complex.ofReal).det ≠ 0 :=
    det_one_sub_smul_ne_zero_of_norm_lt_one hM hx
  have hterm : ∀ v : V, hittingPgf hM 0 u v x * minorDetC M v x =
      (1 - x • M.map Complex.ofReal).det * ((1 - x • M.map Complex.ofReal)⁻¹) u v := fun v ↦ by
    have hess := hittingPgf_mul_minorDetC_div_det_eq_inv hM hIrr u v hx
    have heq : (1 - x • M.map Complex.ofReal).det * (hittingPgf hM 0 u v x *
          (minorDetC M v x / (1 - x • M.map Complex.ofReal).det)) =
        (1 - x • M.map Complex.ofReal).det * ((1 - x • M.map Complex.ofReal)⁻¹) u v :=
      congrArg _ hess
    rw [← heq]
    field_simp [hdet0]
  rw [kemenySeries_def, Finset.sum_congr rfl fun v _ ↦ hterm v, ← Finset.mul_sum, hsum_inv,
    ← div_eq_mul_inv, ← kemenyPoly_aeval_eq_div hM hx1]

/-- Analytic continuation of the functional Kemeny identity to any convergence disc
`Metric.ball (0 : ℂ) R` (`R > 0`) on which `hittingPgf hM 0 u v` converges for every `v : V`. -/
theorem kemenySeries_zero_eq_kemenyPoly {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u : V) {R : ℝ} (hR : 0 < R)
    (hsum : ∀ v : V, Summable (fun k : ℕ ↦ (hittingLaw hM 0 u v).real {k} * R ^ k)) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) R) :
    kemenySeries hM 0 u x = Polynomial.aeval x (kemenyPoly M) := by
  have hAnalK : AnalyticOnNhd ℂ (kemenySeries hM 0 u) (Metric.ball (0 : ℂ) R) :=
    analyticOnNhd_kemenySeries hM hR hsum
  have hAnalP : AnalyticOnNhd ℂ (fun z : ℂ ↦ Polynomial.aeval z (kemenyPoly M))
      (Metric.ball (0 : ℂ) R) :=
    (analyticOnNhd_aeval_polynomial (kemenyPoly M)).mono (Set.subset_univ _)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
      kemenySeries hM 0 u z = Polynomial.aeval z (kemenyPoly M) := by
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ),
        kemenySeries hM 0 u z = Polynomial.aeval z (kemenyPoly M) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      exact kemenySeries_zero_eq_kemenyPoly_of_norm_lt_one hM hIrr u hz
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  exact hAnalK.eqOn_of_preconnected_of_frequently_eq hAnalP
    (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self hR) hfreq hx

/-- On the open disc `Metric.ball 0 (hittingOpenRadius hM hIrr)`, `kemenySeries hM 0 u x` equals
`Polynomial.aeval x (kemenyPoly M)`. -/
theorem kemenySeries_zero_eq_kemenyPoly_hittingOpenRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    kemenySeries hM 0 u x = Polynomial.aeval x (kemenyPoly M) :=
  kemenySeries_zero_eq_kemenyPoly hM hIrr u (zero_lt_one.trans (one_lt_hittingOpenRadius hM hIrr))
    (fun v ↦ summable_hittingLaw_mul_pow_hittingOpenRadius hM hIrr 0 u v) hx

/-- On the closed disc `Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)`,
`kemenySeries hM 0 u x` equals `Polynomial.aeval x (kemenyPoly M)`. -/
theorem kemenySeries_zero_eq_kemenyPoly_hittingClosedRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (u : V) {x : ℂ}
    (hx : x ∈ Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)) :
    kemenySeries hM 0 u x = Polynomial.aeval x (kemenyPoly M) :=
  kemenySeries_zero_eq_kemenyPoly_hittingOpenRadius hM hIrr u
    (Metric.closedBall_subset_ball (hittingClosedRadius_lt_hittingOpenRadius hM hIrr) hx)

/-- On `Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr) \ {1}`,
`kemenySeries hM 0 u x = (1 - x • M.map Complex.ofReal).det / (1 - x)`. -/
theorem kemenySeries_zero_eq_div {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (u : V) {x : ℂ}
    (hx : x ∈ Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)) (hx1 : x ≠ 1) :
    kemenySeries hM 0 u x = (1 - x • M.map Complex.ofReal).det / (1 - x) := by
  rw [kemenySeries_zero_eq_kemenyPoly_hittingClosedRadius hM hIrr u hx,
    kemenyPoly_aeval_eq_div hM hx1]

/-- For every `x ∈ Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)`, `kemenySeries hM 0 u x`
is independent of the starting state `u`. -/
theorem kemenySeries_zero_eq_of_mem_closedBall {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (u w : V) {x : ℂ}
    (hx : x ∈ Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)) :
    kemenySeries hM 0 u x = kemenySeries hM 0 w x := by
  rw [kemenySeries_zero_eq_kemenyPoly_hittingClosedRadius hM hIrr u hx,
    kemenySeries_zero_eq_kemenyPoly_hittingClosedRadius hM hIrr w hx]

/-- Shifted functional Kemeny identity: for any `t : ℕ`, `u : V`, and `x ∈ Metric.ball (0 : ℂ) R`
inside a common convergence disc of `hittingPgf hM 0 w v`,
`kemenySeries hM t u x = x ^ t * Polynomial.aeval x (kemenyPoly M)`. -/
theorem kemenySeries_eq_pow_mul_kemenyPoly {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u : V) {R : ℝ} (hR : 0 < R)
    (hsum : ∀ w v : V, Summable (fun k : ℕ ↦ (hittingLaw hM 0 w v).real {k} * R ^ k)) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) R) :
    kemenySeries hM t u x = x ^ t * Polynomial.aeval x (kemenyPoly M) := by
  have hrow : ∑ w : V, ((M ^ t) u w : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, (isStochasticMatrix_pow hM t).row_sum u, Complex.ofReal_one]
  rw [kemenySeries_def]
  have hterm : ∀ v : V, hittingPgf hM t u v x * minorDetC M v x =
      x ^ t * ∑ w : V, ((M ^ t) u w : ℂ) * (hittingPgf hM 0 w v x * minorDetC M v x) :=
    fun v ↦ by
      rw [hittingPgf_shift_eq hM hIrr t u v (fun w ↦ hsum w v) hx, mul_assoc, Finset.sum_mul,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v, ← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ w : V, ∑ v : V, ((M ^ t) u w : ℂ) * (hittingPgf hM 0 w v x * minorDetC M v x) =
      ((M ^ t) u w : ℂ) * Polynomial.aeval x (kemenyPoly M) := fun w ↦ by
    rw [← Finset.mul_sum, ← kemenySeries_def,
      kemenySeries_zero_eq_kemenyPoly hM hIrr w hR (hsum w) hx]
  rw [Finset.sum_congr rfl fun w _ ↦ hinner w, ← Finset.sum_mul, hrow, one_mul]

/-- On `Metric.ball 0 (hittingOpenRadius hM hIrr)`,
`kemenySeries hM t u x = x ^ t * Polynomial.aeval x (kemenyPoly M)`. -/
theorem kemenySeries_eq_pow_mul_kemenyPoly_hittingOpenRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    kemenySeries hM t u x = x ^ t * Polynomial.aeval x (kemenyPoly M) :=
  kemenySeries_eq_pow_mul_kemenyPoly hM hIrr t u
    (zero_lt_one.trans (one_lt_hittingOpenRadius hM hIrr))
    (fun w v ↦ summable_hittingLaw_mul_pow_hittingOpenRadius hM hIrr 0 w v) hx

/-- On `Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)`,
`kemenySeries hM t u x = x ^ t * Polynomial.aeval x (kemenyPoly M)`. -/
theorem kemenySeries_eq_pow_mul_kemenyPoly_hittingClosedRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u : V) {x : ℂ}
    (hx : x ∈ Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)) :
    kemenySeries hM t u x = x ^ t * Polynomial.aeval x (kemenyPoly M) :=
  kemenySeries_eq_pow_mul_kemenyPoly_hittingOpenRadius hM hIrr t u
    (Metric.closedBall_subset_ball (hittingClosedRadius_lt_hittingOpenRadius hM hIrr) hx)

/-- For every `t : ℕ` and `x ∈ Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)`,
`kemenySeries hM t u x` is independent of the starting state `u`. -/
theorem kemenySeries_eq_of_mem_closedBall {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u w : V) {x : ℂ}
    (hx : x ∈ Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)) :
    kemenySeries hM t u x = kemenySeries hM t w x := by
  rw [kemenySeries_eq_pow_mul_kemenyPoly_hittingClosedRadius hM hIrr t u hx,
    kemenySeries_eq_pow_mul_kemenyPoly_hittingClosedRadius hM hIrr t w hx]

end FunctionalKemenyIdentity

/-! ### 2. Deterministic chains and convergence-radius dichotomy -/

section DeterministicChains

/-- A square matrix `M` represents a deterministic Markov transition rule if every state `u`
transitions to some state `v` with weight `M u v = 1`. -/
def IsDeterministicMatrix {V : Type*} (M : Matrix V V ℝ) : Prop :=
  ∀ u : V, ∃ v : V, M u v = 1

/-- Unfolding formula for `IsDeterministicMatrix`. -/
theorem isDeterministicMatrix_def {V : Type*} (M : Matrix V V ℝ) :
    IsDeterministicMatrix M = ∀ u : V, ∃ v : V, M u v = 1 := rfl

/-- Characterization of `IsDeterministicMatrix`. -/
@[simp, grind =]
theorem isDeterministicMatrix_iff {V : Type*} {M : Matrix V V ℝ} :
    IsDeterministicMatrix M ↔ ∀ u : V, ∃ v : V, M u v = 1 := Iff.rfl

/-- For a row-stochastic matrix `M`, determinism is equivalent to all entries lying in `{0, 1}`. -/
theorem isDeterministicMatrix_iff_zero_or_one {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) :
    IsDeterministicMatrix M ↔ ∀ u v : V, M u v = 0 ∨ M u v = 1 := by
  classical
  rw [isDeterministicMatrix_iff]
  refine ⟨fun h u v ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h u
    by_cases hvw : v = w
    · exact Or.inr (hvw ▸ hw)
    · left
      have hsub : M u v + M u w ≤ ∑ z : V, M u z := by
        rw [← Finset.sum_pair hvw]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun z _ _ ↦ hM.nonneg u z
      rw [hM.row_sum u, hw] at hsub
      exact le_antisymm (by linarith) (hM.nonneg u v)
  · by_contra! hne
    have hzero : ∀ v : V, M u v = 0 := fun v ↦ (h u v).resolve_right (hne v)
    have hsum : ∑ v : V, M u v = 0 := Finset.sum_eq_zero fun v _ ↦ hzero v
    linarith [hM.row_sum u]

end DeterministicChains

section ConvergenceDichotomyAux

private lemma exists_walk_of_reflTransGen {V : Type*} {M : Matrix V V ℝ} {a u : V}
    (h : Relation.ReflTransGen M.supportDigraph.Adj a u) :
    ∃ (n : ℕ) (p : ℕ → V), p 0 = a ∧ p n = u ∧ ∀ i < n, 0 < M (p i) (p (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, p, hp0, hpn, hpos⟩ := ih
    refine ⟨n + 1, fun i ↦ if i ≤ n then p i else c, by simp [hp0], by simp, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | h_eq
    · simp only [hlt.le, ↓reduceIte, Nat.succ_le_of_lt hlt]
      exact hpos i hlt
    · subst h_eq
      simp only [le_refl, ↓reduceIte, show ¬ i + 1 ≤ i by omega]
      exact hpn ▸ hbc

private lemma exists_avoiding_cycle_of_not_isDeterministic {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible)
    (hNot : ¬ IsDeterministicMatrix M) :
    ∃ (u v : V) (L : ℕ) (c : ℕ → V),
      0 < L ∧ v ≠ u ∧ 0 < M u v ∧ c 0 = u ∧ c L = u ∧
        (∀ i ≤ L, c i ≠ v) ∧ ∀ i < L, 0 < M (c i) (c (i + 1)) := by
  classical
  rw [isDeterministicMatrix_iff] at hNot
  push Not at hNot
  obtain ⟨u, hu⟩ := hNot
  have hsum : 0 < ∑ x : V, M u x := by rw [hM.row_sum u]; exact zero_lt_one
  obtain ⟨a, _, ha_pos⟩ := (Finset.sum_pos_iff_of_nonneg fun x _ ↦ hM.nonneg u x).mp hsum
  have hrem : 0 < ∑ x ∈ Finset.univ.erase a, M u x := by
    have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ M u x) (Finset.mem_univ a)
    have ha_lt : M u a < 1 := lt_of_le_of_ne
      ((Finset.single_le_sum (fun x _ ↦ hM.nonneg u x) (Finset.mem_univ a)).trans_eq
        (hM.row_sum u)) (hu a)
    rw [hM.row_sum u] at hadd
    linarith
  obtain ⟨b, hba_mem, hb_pos⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun x _ ↦ hM.nonneg u x).mp hrem
  have hab : a ≠ b := (Finset.mem_erase.mp hba_mem).1.symm
  by_cases hau : a = u
  · exact ⟨u, b, 1, fun _ ↦ u, Nat.one_pos, hau ▸ hab.symm, hb_pos, rfl, rfl,
      fun _ _ ↦ hau ▸ hab, fun _ _ ↦ hau ▸ ha_pos⟩
  · by_cases hbu : b = u
    · exact ⟨u, a, 1, fun _ ↦ u, Nat.one_pos, hbu ▸ hab, ha_pos, rfl, rfl,
        fun _ _ ↦ hbu ▸ hab.symm, fun _ _ ↦ hbu ▸ hb_pos⟩
    · have hex : ∃ n : ℕ, ∃ p : ℕ → V,
          p 0 = a ∧ p n = u ∧ ∀ i < n, 0 < M (p i) (p (i + 1)) :=
        exists_walk_of_reflTransGen (hIrr.isStronglyConnected_supportDigraph a u)
      set r := Nat.find hex
      obtain ⟨p, hp0, hpr, hp_pos⟩ := Nat.find_spec hex
      have hpr' : p r = u := hpr
      have hp_pos' : ∀ i < r, 0 < M (p i) (p (i + 1)) := hp_pos
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hau (hp0.symm.trans (h0 ▸ hpr'))
      by_cases hhit_b : ∃ j ≤ r, p j = b
      · obtain ⟨j, hjr, hj⟩ := hhit_b
        have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ hab (hp0.symm.trans (hj0 ▸ hj))
        have hj_lt : j < r := lt_of_le_of_ne hjr fun hjr' ↦ hbu (hj.symm.trans (hjr' ▸ hpr'))
        have hno_a : ∀ k, j ≤ k → k ≤ r → p k ≠ a := fun k hjk hkr hka ↦
          Nat.find_min hex (by omega : r - k < r)
            ⟨fun i ↦ p (k + i), by simp [hka], by simp [Nat.add_sub_cancel' hkr, hpr'],
              fun i hi ↦ by simpa only [Nat.add_assoc] using hp_pos' (k + i) (by omega)⟩
        refine ⟨u, a, (r - j) + 1, fun i ↦ if i = 0 then u else p (j + (i - 1)), Nat.succ_pos _,
          hau, ha_pos, rfl, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · simp [Nat.add_sub_cancel' hj_lt.le, hpr']
        · rcases eq_or_ne i 0 with rfl | hi0
          · simp only [↓reduceIte]; exact fun h ↦ hau h.symm
          · simp [hi0, hno_a (j + (i - 1)) (by omega) (by omega)]
        · rcases eq_or_ne i 0 with rfl | hi0
          · simpa [hj] using hb_pos
          · simp only [hi0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel]
            rw [show j + i = j + (i - 1) + 1 by omega]
            exact hp_pos' (j + (i - 1)) (by omega)
      · push Not at hhit_b
        refine ⟨u, b, r + 1, fun i ↦ if i = 0 then u else p (i - 1), Nat.succ_pos _,
          hbu, hb_pos, rfl, by simp [hpr'], fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rcases eq_or_ne i 0 with rfl | hi0
          · simp only [↓reduceIte]; exact fun h ↦ hbu h.symm
          · simp [hi0, hhit_b (i - 1) (by omega)]
        · rcases eq_or_ne i 0 with rfl | hi0
          · simpa [hp0] using ha_pos
          · simp only [hi0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel]
            rw [show i = (i - 1) + 1 by omega]
            exact hp_pos' (i - 1) (by omega)

end ConvergenceDichotomyAux

section ConvergenceDichotomy

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma hittingLaw_one_cylinder_ge {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) {u v : V} {n : ℕ} (γ : Fin (n + 2) → V)
    (hγ0 : γ 0 = u) (hγ_last : γ (Fin.last (n + 1)) = v)
    (havoid : ∀ i : Fin (n + 1), γ i.castSucc ≠ v) :
    ∏ i : Fin (n + 1), M (γ i.castSucc) (γ i.succ) ≤
      (hittingLaw hM 1 u v).real {n + 1} := by
  let P := markovChainLaw (Measure.dirac u) (transitionKernel hM)
  let cyl : Set (ℕ → V) := (fun (ω : ℕ → V) (i : Fin (n + 2)) ↦ ω i.1) ⁻¹' {γ}
  have hsub : cyl ⊆ {ω : ℕ → V | hittingTimeGe 1 v ω = ((n + 1 : ℕ) : WithTop ℕ)} := by
    intro ω hω
    have hω_eq : ∀ i : Fin (n + 2), ω i.1 = γ i := fun i ↦ congrFun hω i
    have hle : hittingTimeGe 1 v ω ≤ ((n + 1 : ℕ) : WithTop ℕ) := by
      rw [hittingTimeGe_def]
      exact hittingAfter_le_of_mem (Nat.le_add_left 1 n)
        (Set.mem_singleton_iff.mpr ((hω_eq (Fin.last (n + 1))).trans hγ_last))
    refine le_antisymm hle ?_
    by_contra! hlt
    rw [hittingTimeGe_def, Nat.cast_withTop, hittingAfter_lt_iff] at hlt
    obtain ⟨j, ⟨_, hjn⟩, hjv⟩ := hlt
    exact havoid ⟨j, hjn⟩ ((hω_eq ⟨j, by omega⟩).symm.trans (Set.mem_singleton_iff.mp hjv))
  have hmap : P cyl = (P.map fun (ω : ℕ → V) (i : Fin (n + 2)) ↦ ω i.1) {γ} :=
    (Measure.map_apply (by fun_prop) (measurableSet_singleton γ)).symm
  have hmeas : P cyl = ∏ i : Fin (n + 1), ENNReal.ofReal (M (γ i.castSucc) (γ i.succ)) := by
    rw [hmap, markovChainLaw_map_prefix_apply_singleton (Measure.dirac u)
        (transitionKernel hM) (n + 1) γ,
      Measure.dirac_apply' u (measurableSet_singleton (γ 0)), hγ0, Set.indicator_of_mem rfl,
      Pi.one_apply, one_mul]
    exact Finset.prod_congr rfl fun i _ ↦ transitionKernel_apply_singleton hM _ _
  have hprod_le : ENNReal.ofReal (∏ i : Fin (n + 1), M (γ i.castSucc) (γ i.succ)) ≤
      hittingLaw hM 1 u v {n + 1} := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hM.nonneg _ _), ← hmeas,
      hittingLaw_apply_singleton hM hIrr 1 u v (n + 1)]
    exact measure_mono hsub
  rw [measureReal_def]
  have hto := ENNReal.toReal_mono (measure_ne_top _ _) hprod_le
  rwa [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hM.nonneg _ _)] at hto

private lemma exists_cycle_hittingLaw_ge_of_not_isDeterministic {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (hNot : ¬ IsDeterministicMatrix M) :
    ∃ (u v : V) (L : ℕ) (δ ε : ℝ), 0 < L ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < ε ∧
      ∀ m : ℕ, δ ^ m * ε ≤ (hittingLaw hM 1 u v).real {m * L + 1} := by
  obtain ⟨u, v, L, c, hL, hvu, huv, hc0, hcL, hc_avoid, hc_pos⟩ :=
    exists_avoiding_cycle_of_not_isDeterministic hM hIrr hNot
  let δ : ℝ := ∏ i : Fin L, M (c i.1) (c (i.1 + 1))
  have hδ_pos : 0 < δ := Finset.prod_pos fun i _ ↦ hc_pos i.1 i.isLt
  have hδ_le : δ ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ hM.nonneg _ _) fun i _ ↦
    (Finset.single_le_sum (fun x _ ↦ hM.nonneg _ x) (Finset.mem_univ _)).trans_eq
      (hM.row_sum _)
  refine ⟨u, v, L, δ, M u v, hL, hδ_pos, hδ_le, huv, fun m ↦ ?_⟩
  let γ : ℕ → V := fun t ↦ if t < m * L then c (t % L) else if t = m * L then u else v
  have hγ0 : γ 0 = u := by
    by_cases h0 : 0 < m * L
    · simp [γ, h0, hc0]
    · have hm0 : m * L = 0 := Nat.eq_zero_of_not_pos h0
      simp [γ, hm0]
  have hγ_last : γ (m * L + 1) = v := by
    simp [γ, show ¬ m * L + 1 < m * L by omega]
  have hγ_avoid : ∀ i : Fin (m * L + 1), γ i.1 ≠ v := fun i ↦ by
    dsimp only [γ]
    split_ifs with h1 h2
    · exact hc_avoid _ (Nat.mod_lt i.1 hL).le
    · exact hvu.symm
    · exfalso; have := i.isLt; omega
  have hstep : ∀ t < m * L, M (γ t) (γ (t + 1)) = M (c (t % L)) (c (t % L + 1)) := by
    intro t ht
    have htl : γ t = c (t % L) := by simp [γ, ht]
    rw [htl]
    congr 1
    by_cases hmod : t % L + 1 = L
    · rw [hmod, hcL]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt ht) with hlt | heq
      · have hz : (t + 1) % L = 0 := Nat.dvd_iff_mod_eq_zero.mp
          ⟨t / L + 1, by have hdiv := Nat.div_add_mod t L; linarith⟩
        simp [γ, hlt, hz, hc0]
      · have heq' : t + 1 = m * L := heq
        simp [γ, heq']
    · have hlt_mod : t % L + 1 < L := lt_of_le_of_ne (Nat.mod_lt t hL) hmod
      have hsucc_lt : t + 1 < m * L := by
        have hq : t = L * (t / L) + t % L := (Nat.div_add_mod t L).symm
        have hdiv : t / L < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        nlinarith
      have hmod_succ : (t + 1) % L = t % L + 1 := by
        rw [Nat.add_mod]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hL) with h1 | h1lt
        · omega
        · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hlt_mod]
      simp [γ, hsucc_lt, hmod_succ]
  have hprod : ∏ i : Fin (m * L + 1), M (γ i.1) (γ (i.1 + 1)) = δ ^ m * M u v := by
    rw [Fin.prod_univ_castSucc]
    have hlast : M (γ (Fin.last (m * L)).1) (γ ((Fin.last (m * L)).1 + 1)) = M u v := by
      simp [γ]
    rw [hlast]
    congr 1
    let e : Fin m × Fin L ≃ Fin (m * L) :=
      { toFun := fun p ↦ ⟨p.1.1 * L + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
        invFun := fun k ↦
          (⟨k.1 / L, Nat.div_lt_of_lt_mul (k.isLt.trans_eq (Nat.mul_comm m L))⟩,
            ⟨k.1 % L, Nat.mod_lt k.1 hL⟩)
        left_inv := fun ⟨a, b⟩ ↦ by
          ext
          · simp [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt b.isLt]
          · simp [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
        right_inv := fun k ↦ by ext; simpa [Nat.mul_comm] using Nat.div_add_mod k.1 L }
    simp_rw [Fin.val_castSucc]
    rw [← Fintype.prod_equiv e (fun p ↦ M (γ (e p).1) (γ ((e p).1 + 1)))
        (fun i : Fin (m * L) ↦ M (γ i.1) (γ (i.1 + 1))) (fun _ ↦ rfl),
      Fintype.prod_prod_type]
    have hinner : ∀ a : Fin m, ∏ b : Fin L, M (γ (e (a, b)).1) (γ ((e (a, b)).1 + 1)) = δ :=
      fun a ↦ Finset.prod_congr rfl fun b _ ↦ by
        have hmod : (e (a, b)).1 % L = b.1 := by
          simp [e, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
        rw [hstep _ (e (a, b)).isLt, hmod]
    simp_rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hprod]
  exact hittingLaw_one_cylinder_ge hM hIrr (fun i : Fin (m * L + 2) ↦ γ i.1) hγ0 hγ_last hγ_avoid

/-- For a finite irreducible row-stochastic matrix `M`, every first-return law
`hittingLaw hM 1 u v` has finite support if and only if `M` is deterministic. -/
theorem forall_hittingLaw_one_finite_support_iff_isDeterministicMatrix {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) :
    (∀ u v : V, ∃ N : ℕ, ∀ k > N, (hittingLaw hM 1 u v).real {k} = 0) ↔
      IsDeterministicMatrix M := by
  constructor
  · intro hsupp
    by_contra hNot
    obtain ⟨u, v, L, δ, ε, hL, hδ, _, hε, hbound⟩ :=
      exists_cycle_hittingLaw_ge_of_not_isDeterministic hM hIrr hNot
    obtain ⟨N, hN⟩ := hsupp u v
    have hgt : (N + 1) * L + 1 > N := by nlinarith
    have h0 := hN ((N + 1) * L + 1) hgt
    have hpos : 0 < δ ^ (N + 1) * ε := mul_pos (pow_pos hδ _) hε
    linarith [hbound (N + 1)]
  · intro hDet u v
    choose f hf using hDet
    have hzero : ∀ x y : V, y ≠ f x → M x y = 0 := fun x y hy ↦ by
      have hsub : M x y + M x (f x) ≤ ∑ z : V, M x z := by
        rw [← Finset.sum_pair hy]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun z _ _ ↦ hM.nonneg x z
      rw [hM.row_sum x, hf x] at hsub
      exact le_antisymm (by linarith) (hM.nonneg x y)
    have hpow_M : ∀ (n : ℕ) (x y : V), (M ^ n) x y = if y = f^[n] x then 1 else 0 := by
      intro n
      induction n with
      | zero => intro x y; simp [Matrix.one_apply, eq_comm]
      | succ n ih =>
        intro x y
        rw [pow_succ, Matrix.mul_apply]
        simp_rw [ih x]
        rw [Finset.sum_eq_single (f^[n] x) (fun z _ hz ↦ by simp [hz]) (by simp),
          Function.iterate_succ_apply']
        simp only [↓reduceIte, one_mul]
        by_cases hy : y = f (f^[n] x)
        · simp [hy, hf]
        · simp [hy, hzero (f^[n] x) y hy]
    obtain ⟨k, hk_pos, hk_entry⟩ :=
      (Matrix.transGen_supportDigraph_iff_exists_pow_pos hM.nonneg u v).mp
        ((Matrix.isIrreducible_iff_forall_transGen hM.nonneg).mp hIrr u v)
    have hfv : f^[k] u = v := by
      rw [hpow_M k u v] at hk_entry
      by_contra hne
      simp [Ne.symm hne] at hk_entry
    have hmap_k :
        (markovChainLaw (Measure.dirac u) (transitionKernel hM)).map (fun ω ↦ ω k) =
          Measure.dirac v := by
      rw [Measure.markovChainLaw_map_eval,
        Measure.dirac_bind ((transitionKernel hM) ^ k).measurable]
      refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
      rw [transitionKernel_pow_apply_singleton, hpow_M k u y, hfv,
        Measure.dirac_apply' v (measurableSet_singleton y)]
      by_cases hy : y = v <;> simp [hy]
    have hae_k : ∀ᵐ ω ∂markovChainLaw (Measure.dirac u) (transitionKernel hM), ω k = v :=
      HasLaw.ae_eq_of_dirac ⟨(measurable_pi_apply k).aemeasurable, hmap_k⟩
    refine ⟨k, fun m hm ↦ ?_⟩
    have hnull : markovChainLaw (Measure.dirac u) (transitionKernel hM)
        {ω | hittingTimeGe 1 v ω = (m : WithTop ℕ)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_k)
      intro hωk
      have hle : hittingTimeGe 1 v ω ≤ (k : WithTop ℕ) := by
        rw [hittingTimeGe_def]
        exact hittingAfter_le_of_mem hk_pos (Set.mem_singleton_iff.mpr hωk)
      rw [hω] at hle
      have hmk : m ≤ k := WithTop.coe_le_coe.mp hle
      omega
    rw [hittingLaw_real_singleton hM hIrr 1 u v m, measureReal_def, hnull, ENNReal.toReal_zero]

/-- For a finite irreducible row-stochastic matrix `M`, all first-return probability generating
functions `hittingPgf hM 1 u v` converge on the entire complex plane (i.e. at every radius `R : ℝ`)
if and only if `M` is deterministic. -/
theorem forall_summable_hittingLaw_one_iff_isDeterministicMatrix {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) :
    (∀ (u v : V) (R : ℝ), Summable (fun k : ℕ ↦ (hittingLaw hM 1 u v).real {k} * R ^ k)) ↔
      IsDeterministicMatrix M := by
  constructor
  · intro hsum
    by_contra hNot
    obtain ⟨u, v, L, δ, ε, hL, hδ, hδ1, hε, hbound⟩ :=
      exists_cycle_hittingLaw_ge_of_not_isDeterministic hM hIrr hNot
    let R : ℝ := δ⁻¹ + 1
    have hR_pos : 0 < R := by positivity
    have hsub_tend : Tendsto (fun m : ℕ ↦ (hittingLaw hM 1 u v).real {m * L + 1} * R ^ (m * L + 1))
        atTop (𝓝 0) :=
      (hsum u v R).tendsto_atTop_zero.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by
        have hmL : m ≤ m * L := Nat.le_mul_of_pos_right m hL
        omega⟩)
    have hge : ∀ m : ℕ, ε * R ≤ (hittingLaw hM 1 u v).real {m * L + 1} * R ^ (m * L + 1) := by
      intro m
      have hR1 : 1 < R := by
        have h1δ : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
        dsimp [R]; linarith
      have hδRL : 1 ≤ δ * R ^ L := by
        have hpow : R ≤ R ^ L := le_self_pow₀ hR1.le hL.ne'
        have hδR : 1 ≤ δ * R := by
          calc (1 : ℝ) = δ * δ⁻¹ := (mul_inv_cancel₀ hδ.ne').symm
            _ ≤ δ * (δ⁻¹ + 1) := by gcongr; linarith
        exact hδR.trans (mul_le_mul_of_nonneg_left hpow hδ.le)
      have hterm : ε * R ≤ (δ ^ m * ε) * R ^ (m * L + 1) := by
        calc ε * R = ε * R * 1 ^ m := by ring
          _ ≤ ε * R * (δ * R ^ L) ^ m := by gcongr
          _ = (δ ^ m * ε) * R ^ (m * L + 1) := by
            rw [mul_pow, ← pow_mul, pow_succ, mul_comm L m]; ring
      exact hterm.trans (mul_le_mul_of_nonneg_right (hbound m) (pow_nonneg hR_pos.le _))
    linarith [ge_of_tendsto hsub_tend (Eventually.of_forall hge), mul_pos hε hR_pos]
  · intro hDet u v R
    obtain ⟨N, hN⟩ :=
      (forall_hittingLaw_one_finite_support_iff_isDeterministicMatrix hM hIrr).mpr hDet u v
    exact summable_of_ne_finset_zero (s := Finset.Iic N) fun k hk ↦ by
      simp only [Finset.mem_Iic, not_le] at hk
      rw [hN k hk, zero_mul]

/-- Explicit `Fin 2` witness: for the uniform transition matrix `M i j = 1 / 2`, the Kemeny
polynomial is identically `1` (entire on `ℂ`), whereas `∑ k, (hittingLaw hM 0 0 1).real {k} * 2 ^ k`
diverges. -/
theorem exists_fin_two_kemenyPoly_entire_not_summable_hittingLaw :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : IsStochasticMatrix M),
      M.IsIrreducible ∧ kemenyPoly M = 1 ∧
        ¬ Summable (fun k : ℕ ↦ (hittingLaw hM 0 (0 : Fin 2) 1).real {k} * (2 : ℝ) ^ k) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1 / 2
  have hM : IsStochasticMatrix M :=
    (isStochasticMatrix_iff M).mpr ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp [M]⟩
  have hIrr : M.IsIrreducible :=
    (Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hM.nonneg).mpr
      ⟨fun i j ↦ Relation.ReflTransGen.single (show 0 < M i j by dsimp [M]; norm_num),
        fun _ ↦ ⟨0, by dsimp [M]; norm_num⟩⟩
  have hdet : detOneSubPoly M = 1 - Polynomial.X := by
    rw [detOneSubPoly_def, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue,
      zero_ne_one, ↓reduceIte, one_ne_zero]
    dsimp only [Matrix.map_apply, M]
    have hhalf : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← map_add]; norm_num
    calc (1 - X * C (1 / 2 : ℝ)) * (1 - X * C (1 / 2 : ℝ)) -
          (0 - X * C (1 / 2 : ℝ)) * (0 - X * C (1 / 2 : ℝ))
        = 1 - X * (C (1 / 2 : ℝ) + C (1 / 2 : ℝ)) := by ring
      _ = 1 - X := by rw [hhalf, mul_one]
  have h1X : (1 - Polynomial.X : Polynomial ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrArg (Polynomial.eval 0) h; simp at h0
  refine ⟨M, hM, hIrr, by rw [kemenyPoly_def, hdet, EuclideanDomain.div_self h1X], fun hsum ↦ ?_⟩
  have hbound : ∀ k : ℕ, 1 ≤ k → 1 ≤ (hittingLaw hM 0 (0 : Fin 2) 1).real {k} * (2 : ℝ) ^ k := by
    intro k hk
    let P := markovChainLaw (Measure.dirac (0 : Fin 2)) (transitionKernel hM)
    let w : Fin (k + 1) → Fin 2 := fun i ↦ if i.1 = k then 1 else 0
    have hsub : (fun (ω : ℕ → Fin 2) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' {w} ⊆
        {ω : ℕ → Fin 2 | hittingTimeGe 0 (1 : Fin 2) ω = (k : WithTop ℕ)} := by
      intro ω hω
      have hω_eq : ∀ i : Fin (k + 1), ω i.1 = w i := fun i ↦ congrFun hω i
      have hle : hittingTimeGe 0 (1 : Fin 2) ω ≤ (k : WithTop ℕ) := by
        rw [hittingTimeGe_def]
        exact hittingAfter_le_of_mem (Nat.zero_le k)
          (Set.mem_singleton_iff.mpr (by simpa [w] using hω_eq ⟨k, Nat.lt_succ_self k⟩))
      refine le_antisymm hle ?_
      by_contra! hlt
      rw [hittingTimeGe_def, Nat.cast_withTop, hittingAfter_lt_iff] at hlt
      obtain ⟨j, ⟨_, hjk⟩, hj1⟩ := hlt
      have hj_eq := hω_eq ⟨j, by omega⟩
      simp only [w, hjk.ne, ↓reduceIte] at hj_eq
      exact zero_ne_one (hj_eq.symm.trans (Set.mem_singleton_iff.mp hj1))
    have hmeas : P ((fun (ω : ℕ → Fin 2) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' {w}) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton w),
        markovChainLaw_map_prefix_apply_singleton (Measure.dirac (0 : Fin 2))
          (transitionKernel hM) k w,
        Measure.dirac_apply' (0 : Fin 2) (measurableSet_singleton (w 0)),
        show w 0 = 0 from ite_eq_right_iff.mpr fun h ↦ (Nat.ne_of_gt hk h.symm).elim,
        Set.indicator_of_mem rfl, Pi.one_apply, one_mul]
      simp_rw [transitionKernel_apply_singleton hM]
      simp [M, ENNReal.ofReal_pow, ← ENNReal.inv_pow]
    have hreal : (1 / 2 : ℝ) ^ k ≤ (hittingLaw hM 0 (0 : Fin 2) 1).real {k} := by
      rw [hittingLaw_real_singleton hM hIrr 0 0 1 k, measureReal_def]
      have hto := ENNReal.toReal_mono (measure_ne_top _ _)
        (hmeas ▸ measure_mono hsub : ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≤ P _)
      rwa [ENNReal.toReal_ofReal (by positivity)] at hto
    calc (1 : ℝ) = (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ (hittingLaw hM 0 (0 : Fin 2) 1).real {k} * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hreal (by positivity)
  have h10 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hsum.tendsto_atTop_zero (eventually_atTop.mpr ⟨1, hbound⟩)
  norm_num at h10

end ConvergenceDichotomy

/-! ### 3. Coefficient extraction, moment integrability, and `\label{eq:geid3}` -/

section MinorPolyDerivatives

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hasDerivAt_polynomial_eval (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p.eval t) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun t : ℝ ↦ (p + q).eval t) = (fun t : ℝ ↦ p.eval t) + fun t : ℝ ↦ q.eval t :=
      funext fun t ↦ Polynomial.eval_add
    rw [heq, Polynomial.derivative_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc] using
      (hasDerivAt_pow n x).const_mul a

private lemma iteratedDeriv_polynomial_eval_zero (p : Polynomial ℝ) (s : ℕ) :
    iteratedDeriv s (fun t : ℝ ↦ p.eval t) 0 = (s.factorial : ℝ) * p.coeff s := by
  induction s generalizing p with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ s ih =>
    have hderiv : deriv (fun t : ℝ ↦ p.eval t) = fun t : ℝ ↦ p.derivative.eval t :=
      funext fun x ↦ (hasDerivAt_polynomial_eval p x).deriv
    rw [iteratedDeriv_succ', hderiv, ih p.derivative, Polynomial.coeff_derivative,
      Nat.factorial_succ]
    push_cast; ring

/-- For `s ≥ Fintype.card V`, the `s`-th coefficient of `minorDetPoly M v` vanishes. -/
theorem minorDetPoly_coeff_eq_zero_of_card_le (M : Matrix V V ℝ) (v : V) {s : ℕ}
    (hs : Fintype.card V ≤ s) : (minorDetPoly M v).coeff s = 0 := by
  have : Nonempty V := ⟨v⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_minorDetPoly_le M v) (by omega))

/-- Taylor coefficient `(minorDetPoly M v).coeff s = iteratedDeriv s (minorDet M v) 0 / s!`. -/
theorem minorDetPoly_coeff_eq_iteratedDeriv (M : Matrix V V ℝ) (v : V) (s : ℕ) :
    (minorDetPoly M v).coeff s = iteratedDeriv s (minorDet M v) 0 / (s.factorial : ℝ) := by
  have heq : minorDet M v = fun t : ℝ ↦ (minorDetPoly M v).eval t :=
    funext fun t ↦ (minorDetPoly_eval M v t).symm
  rw [heq, iteratedDeriv_polynomial_eval_zero]
  have hfac : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  field_simp [hfac]

private lemma minorDetC_eq_sum_Iic (M : Matrix V V ℝ) (v : V) (z : ℂ) :
    minorDetC M v z =
      ∑ s ∈ Finset.Iic (Fintype.card V - 1), ((minorDetPoly M v).coeff s : ℂ) * z ^ s := by
  rw [← minorDetPoly_aeval M v z, Polynomial.aeval_eq_sum_range]
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ ↦ rfl
  · intro s hs
    rw [Finset.mem_range] at hs; rw [Finset.mem_Iic]
    exact Nat.le_trans (Nat.le_of_lt_succ hs) (natDegree_minorDetPoly_le M v)
  · intro s hs
    obtain ⟨_, hnot⟩ := Finset.mem_sdiff.mp hs
    rw [Finset.mem_range, not_lt] at hnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hnot]; simp

private lemma sum_Iic_coeff_minorDetPoly {M : Matrix V V ℝ} (v : V) :
    ∑ s ∈ Finset.Iic (Fintype.card V - 1), (minorDetPoly M v).coeff s =
      stationaryDetMeasure M v := by
  have : Nonempty V := ⟨v⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hIic : Finset.Iic (Fintype.card V - 1) = Finset.range (Fintype.card V) := by
    ext s; simp only [Finset.mem_Iic, Finset.mem_range]; omega
  rw [hIic]
  have hlt : (minorDetPoly M v).natDegree < Fintype.card V :=
    lt_of_le_of_lt (natDegree_minorDetPoly_le M v) (by omega)
  have heval := Polynomial.eval_eq_sum_range' hlt (1 : ℝ)
  simp only [one_pow, mul_one, minorDetPoly_eval] at heval
  rw [← heval, stationaryDetMeasure_def]

end MinorPolyDerivatives

section CoefficientExtractionAndMoments

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The `m`-th Taylor coefficient $K_{u,m}^{\ge t}$ of the Kemeny generating series
$\mathbf{K}_u^{\ge t}(x)$, computed explicitly via Cauchy product with `minorDetPoly`. -/
noncomputable def kemenyCoeff {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (t : ℕ) (u : V)
    (m : ℕ) : ℝ :=
  ∑ s ∈ Finset.Iic (min m (Fintype.card V - 1)), ∑ v : V,
    (hittingLaw hM t u v).real {m - s} * (minorDetPoly M v).coeff s

/-- Unfolding formula for `kemenyCoeff`. -/
theorem kemenyCoeff_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (t : ℕ) (u : V)
    (m : ℕ) :
    kemenyCoeff hM t u m =
      ∑ s ∈ Finset.Iic (min m (Fintype.card V - 1)), ∑ v : V,
        (hittingLaw hM t u v).real {m - s} * (minorDetPoly M v).coeff s := rfl

private lemma kemenyCoeff_eq_sum_Iic {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (t : ℕ)
    (u : V) (m : ℕ) :
    kemenyCoeff hM t u m =
      ∑ s ∈ Finset.Iic (Fintype.card V - 1), ∑ v : V,
        if s ≤ m then (hittingLaw hM t u v).real {m - s} * (minorDetPoly M v).coeff s else 0 := by
  rw [kemenyCoeff_def]
  have hfilter : Finset.Iic (min m (Fintype.card V - 1)) =
      (Finset.Iic (Fintype.card V - 1)).filter (· ≤ m) := by
    ext s; simp only [Finset.mem_Iic, Finset.mem_filter, le_min_iff, and_comm]
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with hsm
  · rfl
  · simp

private lemma hasFPowerSeriesOnBall_aeval_polynomial (p : Polynomial ℝ) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ Polynomial.aeval z p)
      (.ofScalars ℂ fun m ↦ (p.coeff m : ℂ)) 0 ⊤ := by
  let q := FormalMultilinearSeries.ofScalars ℂ fun m ↦ (p.coeff m : ℂ)
  have hrad : q.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ q.le_radius_of_summable_norm ?_
    refine summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    simp [q, Polynomial.coeff_eq_zero_of_natDegree_lt hm]
  refine ⟨hrad.ge, WithTop.top_pos, fun {z} _ ↦ ?_⟩
  have hsum : ∑ m ∈ Finset.range (p.natDegree + 1), q m (fun _ ↦ z) = Polynomial.aeval z p := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [q, Complex.real_smul, mul_comm]
  rw [zero_add, ← hsum]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hm]

/-- On the open disc `Metric.ball 0 (hittingOpenRadius hM hIrr)`, `kemenySeries hM t u` has formal
power series `.ofScalars ℂ (fun m ↦ (kemenyCoeff hM t u m : ℂ))`. -/
theorem hasFPowerSeriesOnBall_kemenySeries {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u : V) :
    HasFPowerSeriesOnBall (kemenySeries hM t u)
      (.ofScalars ℂ fun m ↦ (kemenyCoeff hM t u m : ℂ)) 0
      (ENNReal.ofReal (hittingOpenRadius hM hIrr)) := by
  let R := hittingOpenRadius hM hIrr
  have hR_pos : 0 < R := zero_lt_one.trans (one_lt_hittingOpenRadius hM hIrr)
  let q := FormalMultilinearSeries.ofScalars ℂ fun m ↦ (kemenyCoeff hM t u m : ℂ)
  have hrad : ENNReal.ofReal R ≤ q.radius := by
    have hsum_abs : Summable (fun m : ℕ ↦ ‖q m‖ * R ^ m) := by
      let g : ℕ → V → ℕ → ℝ := fun s v m ↦
        if s ≤ m then (hittingLaw hM t u v).real {m - s} * |(minorDetPoly M v).coeff s| * R ^ m
        else 0
      have hg_sum : ∀ (s : ℕ) (v : V), Summable (g s v) := fun s v ↦ by
        have hbase : Summable (fun k : ℕ ↦
            (hittingLaw hM t u v).real {k} * |(minorDetPoly M v).coeff s| * R ^ (k + s)) :=
          ((summable_hittingLaw_mul_pow_hittingOpenRadius hM hIrr t u v).mul_left
            (|(minorDetPoly M v).coeff s| * R ^ s)).congr fun k ↦ by rw [pow_add]; ring
        refine ((add_left_injective s).summable_iff fun m hm ↦ ?_).mp ?_
        · have hnot : ¬ s ≤ m := fun hle ↦ hm ⟨m - s, by dsimp; omega⟩
          simp [g, hnot]
        · exact hbase.congr fun k ↦ by simp [g, add_comm k s]
      have htot : Summable (fun m : ℕ ↦ ∑ s ∈ Finset.Iic (Fintype.card V - 1),
          ∑ v : V, g s v m) :=
        summable_sum fun s _ ↦ summable_sum fun v _ ↦ hg_sum s v
      refine htot.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR_pos.le m))
        fun m ↦ ?_
      rw [show ‖q m‖ = |kemenyCoeff hM t u m| by simp [q], kemenyCoeff_eq_sum_Iic hM t u m]
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (pow_nonneg hR_pos.le m)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (pow_nonneg hR_pos.le m)).trans_eq ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with hsm
      · rw [abs_mul, abs_of_nonneg measureReal_nonneg]; simp [g, hsm]
      · simp [g, hsm]
    have hr := q.le_radius_of_summable_norm (r := R.toNNReal)
      (hsum_abs.congr fun m ↦ by simp [Real.coe_toNNReal R hR_pos.le])
    simpa only [ENNReal.coe_nnreal_eq, Real.coe_toNNReal R hR_pos.le] using hr
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hR_pos, fun {z} hz ↦ ?_⟩
  have hterm : ∀ (s : ℕ) (v : V), HasSum (fun m : ℕ ↦
      if s ≤ m then ((hittingLaw hM t u v).real {m - s} : ℂ) *
        ((minorDetPoly M v).coeff s : ℂ) * z ^ m else 0)
      (hittingPgf hM t u v z * (((minorDetPoly M v).coeff s : ℂ) * z ^ s)) := fun s v ↦ by
    have hpgf := (hasFPowerSeriesOnBall_hittingPgf_hittingOpenRadius hM hIrr t u v).hasSum hz
    rw [zero_add] at hpgf
    have hpgf' : HasSum (fun k : ℕ ↦ ((hittingLaw hM t u v).real {k} : ℂ) * z ^ k *
          (((minorDetPoly M v).coeff s : ℂ) * z ^ s))
        (hittingPgf hM t u v z * (((minorDetPoly M v).coeff s : ℂ) * z ^ s)) :=
      (hpgf.mul_right _).congr_fun fun k ↦ by simp [smul_eq_mul, mul_comm]
    refine ((add_left_injective s).hasSum_iff fun m hm ↦ ?_).mp ?_
    · have hnot : ¬ s ≤ m := fun hle ↦ hm ⟨m - s, by dsimp; omega⟩
      simp [hnot]
    · exact hpgf'.congr_fun fun k ↦ by
        simp only [Function.comp_apply, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right,
          pow_add]
        ring
  have hsum_v : ∀ v : V, HasSum (fun m : ℕ ↦ ∑ s ∈ Finset.Iic (Fintype.card V - 1),
      if s ≤ m then ((hittingLaw hM t u v).real {m - s} : ℂ) *
        ((minorDetPoly M v).coeff s : ℂ) * z ^ m else 0)
      (hittingPgf hM t u v z * minorDetC M v z) := fun v ↦ by
    have hs := hasSum_sum (s := Finset.Iic (Fintype.card V - 1)) fun s _ ↦ hterm s v
    rwa [← Finset.mul_sum, ← minorDetC_eq_sum_Iic M v z] at hs
  have hsum_all := hasSum_sum fun v (_ : v ∈ Finset.univ) ↦ hsum_v v
  rw [← kemenySeries_def hM t u z] at hsum_all
  rw [zero_add]
  refine hsum_all.congr_fun fun m ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    kemenyCoeff_eq_sum_Iic hM t u m, Finset.sum_comm]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp [mul_comm]

/-- Coefficient extraction identity: the `m`-th coefficient of `kemenySeries hM t u` equals the
`m`-th coefficient of `Polynomial.X ^ t * kemenyPoly M` (and is independent of `u`). -/
theorem kemenyCoeff_eq_kemenyPoly_coeff {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u : V) (m : ℕ) :
    kemenyCoeff hM t u m = (Polynomial.X ^ t * kemenyPoly M).coeff m := by
  have : Nonempty V := ⟨u⟩
  have hR_pos : 0 < hittingOpenRadius hM hIrr :=
    zero_lt_one.trans (one_lt_hittingOpenRadius hM hIrr)
  have h1 : HasFPowerSeriesAt (kemenySeries hM t u)
      (.ofScalars ℂ fun k ↦ (kemenyCoeff hM t u k : ℂ)) 0 :=
    (hasFPowerSeriesOnBall_kemenySeries hM hIrr t u).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (fun z : ℂ ↦ Polynomial.aeval z (Polynomial.X ^ t * kemenyPoly M))
      (.ofScalars ℂ fun k ↦ ((Polynomial.X ^ t * kemenyPoly M).coeff k : ℂ)) 0 :=
    (hasFPowerSeriesOnBall_aeval_polynomial (Polynomial.X ^ t * kemenyPoly M)).hasFPowerSeriesAt
  have hev : kemenySeries hM t u =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ Polynomial.aeval z (Polynomial.X ^ t * kemenyPoly M) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR_pos] with z hz
    rw [kemenySeries_eq_pow_mul_kemenyPoly_hittingOpenRadius hM hIrr t u hz, map_mul, map_pow,
      Polynomial.aeval_X]
  have hm := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p m fun _ ↦ (1 : ℂ))
    (h1.eq_formalMultilinearSeries_of_eventually h2 hev)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hm
  exact Complex.ofReal_inj.mp hm

/-- Independence of the Taylor coefficients `kemenyCoeff hM t u m` on the starting state `u`. -/
theorem kemenyCoeff_eq_const {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u w : V) (m : ℕ) :
    kemenyCoeff hM t u m = kemenyCoeff hM t w m := by
  rw [kemenyCoeff_eq_kemenyPoly_coeff hM hIrr t u m, kemenyCoeff_eq_kemenyPoly_coeff hM hIrr t w m]

/-- For `m ≥ t + Fintype.card V`, `kemenyCoeff hM t u m = 0`. -/
theorem kemenyCoeff_eq_zero_of_add_card_le {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u : V) {m : ℕ} (hm : t + Fintype.card V ≤ m) :
    kemenyCoeff hM t u m = 0 := by
  have : Nonempty V := ⟨u⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hdeg : (Polynomial.X ^ t * kemenyPoly M).natDegree < m := by
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    have hX : ((Polynomial.X : Polynomial ℝ) ^ t).natDegree ≤ t := Polynomial.natDegree_X_pow_le t
    have hK := natDegree_kemenyPoly_le hM
    omega
  rw [kemenyCoeff_eq_kemenyPoly_coeff hM hIrr t u m, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]

/-- For `m ≥ Fintype.card V`, `kemenyCoeff hM 0 u m = 0`. -/
theorem kemenyCoeff_zero_eq_zero_of_card_le {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u : V) {m : ℕ} (hm : Fintype.card V ≤ m) :
    kemenyCoeff hM 0 u m = 0 :=
  kemenyCoeff_eq_zero_of_add_card_le hM hIrr 0 u (by simpa using hm)

private lemma analyticAt_complexPgf_one {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u v : V) :
    AnalyticAt ℂ (Combinatorics.Analytic.complexPgf (hittingLaw hM t u v)) 1 := by
  have : Nonempty V := ⟨u⟩
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    exact one_lt_hittingOpenRadius hM hIrr
  rw [show Combinatorics.Analytic.complexPgf (hittingLaw hM t u v) = hittingPgf hM t u v from
    (funext (hittingPgf_def hM t u v)).symm]
  exact analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr t u v 1 h1

/-- For an irreducible finite Markov chain, `Nat.cast : ℕ → ℝ` is integrable under `hittingLaw`. -/
theorem integrable_natCast_hittingLaw {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u v : V) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (hittingLaw hM t u v) :=
  (Combinatorics.Analytic.deriv_complexPgf_one (analyticAt_complexPgf_one hM hIrr t u v)).1

/-- Summability of the first-moment series `k ↦ k * (hittingLaw hM t u v).real {k}`. -/
theorem summable_natCast_mul_hittingLaw {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u v : V) :
    Summable (fun k : ℕ ↦ (k : ℝ) * (hittingLaw hM t u v).real {k}) := by
  simpa only [Nat.descFactorial_one] using
    (Combinatorics.Analytic.summable_descFactorial_complexPgf_of_analyticAt_one
      (analyticAt_complexPgf_one hM hIrr t u v) 1).1

/-- Series form `meanHittingTimeReal hM t u v = ∑' k, k * (hittingLaw hM t u v).real {k}`. -/
theorem meanHittingTimeReal_eq_tsum {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u v : V) :
    meanHittingTimeReal hM t u v = ∑' k : ℕ, (k : ℝ) * (hittingLaw hM t u v).real {k} := by
  rw [meanHittingTimeReal_def,
    MeasureTheory.integral_countable (integrable_natCast_hittingLaw hM hIrr t u v)]
  exact tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm]

/-- Finite-range representation of `∑' m, m * kemenyCoeff hM 1 u m`. -/
theorem sum_mul_kemenyCoeff_one_eq_range {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u : V) :
    ∑' m : ℕ, (m : ℝ) * kemenyCoeff hM 1 u m =
      ∑ m ∈ Finset.range (Fintype.card V + 1), (m : ℝ) * kemenyCoeff hM 1 u m := by
  refine tsum_eq_sum fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [kemenyCoeff_eq_zero_of_add_card_le hM hIrr 1 u (by omega), mul_zero]

private lemma hasSum_hittingLaw_real_singleton {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (t : ℕ) (u v : V) :
    HasSum (fun r : ℕ ↦ (hittingLaw hM t u v).real {r}) 1 := by
  simpa only [one_pow, mul_one, TauCeti.Probability.pgf_one, probReal_univ] using
    TauCeti.Probability.hasSum_pgf (hittingLaw hM t u v) (t := (1 : ℝ)) (by simp)

/-- Repaired first-moment identity for `kemenyCoeff`: `∑' m, m * kemenyCoeff hM 1 u m` equals
`detPartitionSum M * stationaryHittingMean hM 1 u` plus a `u`-independent minor-derivative sum. -/
theorem sum_mul_kemenyCoeff_one_eq {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u : V) :
    ∑' m : ℕ, (m : ℝ) * kemenyCoeff hM 1 u m =
      detPartitionSum M * stationaryHittingMean hM 1 u +
        ∑ v : V, ∑ s ∈ Finset.Icc 1 (Fintype.card V - 1),
          iteratedDeriv s (minorDet M v) 0 / ((s - 1).factorial : ℝ) := by
  let D := Fintype.card V - 1
  let f : ℕ → V → ℕ → ℝ := fun s v m ↦
    if s ≤ m then (m : ℝ) * (hittingLaw hM 1 u v).real {m - s} * (minorDetPoly M v).coeff s else 0
  have hf_sum : ∀ (s : ℕ) (v : V), Summable (f s v) := fun s v ↦ by
    have h1 := (summable_natCast_mul_hittingLaw hM hIrr 1 u v).mul_right
      ((minorDetPoly M v).coeff s)
    have h2 := ((hasSum_hittingLaw_real_singleton hM 1 u v).summable.mul_left (s : ℝ)).mul_right
      ((minorDetPoly M v).coeff s)
    have hbase := (h1.add h2).congr fun r ↦ show _ = ((r + s : ℕ) : ℝ) *
        (hittingLaw hM 1 u v).real {r} * (minorDetPoly M v).coeff s by push_cast; ring
    refine ((add_left_injective s).summable_iff fun m hm ↦ ?_).mp ?_
    · have hnot : ¬ s ≤ m := fun hle ↦ hm ⟨m - s, by dsimp; omega⟩
      simp [f, hnot]
    · exact hbase.congr fun r ↦ by simp [f]
  have hrew : (fun m : ℕ ↦ (m : ℝ) * kemenyCoeff hM 1 u m) =
      fun m : ℕ ↦ ∑ s ∈ Finset.Iic D, ∑ v : V, f s v m := by
    ext m
    rw [kemenyCoeff_eq_sum_Iic hM 1 u m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs with hsm <;> simp [f, hsm, mul_assoc]
  rw [hrew, Summable.tsum_finsetSum fun s _ ↦ summable_sum fun v _ ↦ hf_sum s v]
  simp_rw [Summable.tsum_finsetSum fun v _ ↦ hf_sum _ v]
  rw [Finset.sum_comm]
  have hinner : ∀ (v : V) (s : ℕ), ∑' m : ℕ, f s v m =
      meanHittingTimeReal hM 1 u v * (minorDetPoly M v).coeff s +
        (s : ℝ) * (minorDetPoly M v).coeff s := fun v s ↦ by
    have h1 : Summable (fun r : ℕ ↦
        (r : ℝ) * (hittingLaw hM 1 u v).real {r} * (minorDetPoly M v).coeff s) :=
      (summable_natCast_mul_hittingLaw hM hIrr 1 u v).mul_right _
    have h2 : Summable (fun r : ℕ ↦
        (s : ℝ) * (hittingLaw hM 1 u v).real {r} * (minorDetPoly M v).coeff s) :=
      ((hasSum_hittingLaw_real_singleton hM 1 u v).summable.mul_left _).mul_right _
    have hshift : ∑' m : ℕ, f s v m = ∑' r : ℕ, f s v (r + s) := by
      refine ((add_left_injective s).tsum_eq fun m hm ↦ ?_).symm
      by_cases hsm : s ≤ m
      · exact ⟨m - s, Nat.sub_add_cancel hsm⟩
      · exfalso; apply hm; simp [f, hsm]
    rw [hshift]
    have hsplit : (fun r : ℕ ↦ f s v (r + s)) = fun r : ℕ ↦
        (r : ℝ) * (hittingLaw hM 1 u v).real {r} * (minorDetPoly M v).coeff s +
          (s : ℝ) * (hittingLaw hM 1 u v).real {r} * (minorDetPoly M v).coeff s := by
      ext r; simp only [f, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add]; ring
    rw [hsplit, h1.tsum_add h2, tsum_mul_right, ← meanHittingTimeReal_eq_tsum hM hIrr 1 u v,
      tsum_mul_right, tsum_mul_left, (hasSum_hittingLaw_real_singleton hM 1 u v).tsum_eq, mul_one]
  simp_rw [hinner, Finset.sum_add_distrib]
  congr 1
  · rw [← kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr 1 u,
      kemenyWeightedSum_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_sum, sum_Iic_coeff_minorDetPoly v]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hIic : Finset.Iic D = insert 0 (Finset.Icc 1 D) := by
      ext s; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIic, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [minorDetPoly_coeff_eq_iteratedDeriv M v s, ← Nat.mul_factorial_pred (by omega : s ≠ 0)]
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : ((s - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hs_ne, hfac_ne]

end CoefficientExtractionAndMoments

/-! ### 4. Kemeny's constancy theorem and Corollary 1.3 -/

section KemenyHelpers

private lemma hittingAfter_zero_eq_one_of_notMem {V : Type*} {A : Set V} {ω : ℕ → V}
    (hω : ω 0 ∉ A) :
    hittingAfter (fun n (w : ℕ → V) ↦ w n) A 0 ω =
      hittingAfter (fun n (w : ℕ → V) ↦ w n) A 1 ω := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rw [hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m)]
  refine ⟨fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · exact absurd hjA hω
  · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩

private noncomputable def hittingNatProdFun {V : Type*} (t : ℕ) (p : (ℕ → V) × V) : ℝ :=
  (hittingTimeGeNat t p.2 p.1 : ℝ)

private lemma hittingNatProdFun_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ)
    (p : (ℕ → V) × V) :
    hittingNatProdFun t p =
      ∑ v : V, (hittingTimeGeNat t v p.1 : ℝ) * (if p.2 = v then (1 : ℝ) else 0) := by
  rw [hittingNatProdFun, Finset.sum_eq_single p.2]
  · simp
  · intro v _ hv; simp [hv.symm]
  · intro hmem; exact absurd (Finset.mem_univ p.2) hmem

private lemma hittingAfter_eq_hittingNatProdFun_comp {V Ω : Type*} (C : ℕ → Ω → V) (X : Ω → V)
    (t : ℕ) :
    (fun ω ↦ (((hittingAfter C {X ω} t ω).untopD 0 : ℕ) : ℝ)) =
      hittingNatProdFun t ∘ fun ω ↦ ((fun n ↦ C n ω), X ω) := rfl

end KemenyHelpers

section KemenyConstancy

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Kemeny's constancy theorem** (unnormalized weighted sum): for an irreducible finite Markov
chain, `kemenyWeightedSum hM 1 u` is independent of the starting state `u : V`. -/
theorem kemenyWeightedSum_one_eq_const {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u w : V) :
    kemenyWeightedSum hM 1 u = kemenyWeightedSum hM 1 w := by
  have hu := sum_mul_kemenyCoeff_one_eq hM hIrr u
  have hw := sum_mul_kemenyCoeff_one_eq hM hIrr w
  have hcoeff : ∑' m : ℕ, (m : ℝ) * kemenyCoeff hM 1 u m =
      ∑' m : ℕ, (m : ℝ) * kemenyCoeff hM 1 w m :=
    tsum_congr fun m ↦ by rw [kemenyCoeff_eq_const hM hIrr 1 u w m]
  rw [← kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr 1 u] at hu
  rw [← kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr 1 w] at hw
  linarith

/-- **Kemeny's constancy theorem** (stationary hitting mean): for an irreducible finite Markov
chain, `stationaryHittingMean hM 1 u` is independent of the starting state `u : V`. -/
theorem stationaryHittingMean_one_eq_const {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u w : V) :
    stationaryHittingMean hM 1 u = stationaryHittingMean hM 1 w := by
  have : Nonempty V := ⟨u⟩
  have hZ : detPartitionSum M ≠ 0 := (detPartitionSum_pos hM hIrr).ne'
  have hQ := kemenyWeightedSum_one_eq_const hM hIrr u w
  rw [kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr 1 u,
    kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr 1 w] at hQ
  exact mul_left_cancel₀ hZ hQ

private lemma integrable_hittingNat_term_prod {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V) :
    Integrable (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat t v p.1 : ℝ) *
        (if p.2 = v then (1 : ℝ) else 0))
      ((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
        (isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure) := by
  have h_hit : Integrable (fun w : ℕ → V ↦ (hittingTimeGeNat t v w : ℝ))
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)) := by
    have hint := integrable_natCast_hittingLaw hM hIrr t u v
    rw [hittingLaw_def] at hint
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (measurable_hittingTimeGeNat t v).aemeasurable).mp hint
  have h_ind : Integrable (fun x : V ↦ if x = v then (1 : ℝ) else 0)
      (isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure :=
    Integrable.of_bound (Measurable.ite (measurableSet_singleton v)
      measurable_const measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        split_ifs <;> norm_num)
  exact h_hit.mul_prod h_ind

/-- Integrability of the stationary-target hitting time on the canonical product space
`(ℕ → V) × V`. -/
theorem integrable_hittingTimeGeNat_prod_stationary {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u : V) :
    Integrable (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat t p.2 p.1 : ℝ))
      ((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
        (isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure) := by
  change Integrable (hittingNatProdFun t) _
  rw [show hittingNatProdFun (V := V) t = fun p : (ℕ → V) × V ↦
      ∑ v : V, (hittingTimeGeNat t v p.1 : ℝ) * (if p.2 = v then (1 : ℝ) else 0) from
    funext (hittingNatProdFun_eq_sum t)]
  exact integrable_finsetSum Finset.univ fun v _ ↦ integrable_hittingNat_term_prod hM hIrr t u v

/-- Product-space expectation formula: the integral of `hittingTimeGeNat t p.2 p.1` against the
independent product of `markovChainLaw (Measure.dirac u) (transitionKernel hM)` and the stationary
distribution equals `stationaryHittingMean hM t u`. -/
theorem integral_hittingTimeGeNat_prod_stationary_eq {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u : V) :
    ∫ p : (ℕ → V) × V, (hittingTimeGeNat t p.2 p.1 : ℝ)
        ∂((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
          (isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure) =
      stationaryHittingMean hM t u := by
  let μC := markovChainLaw (Measure.dirac u) (transitionKernel hM)
  let ρ := (isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure
  change ∫ p, hittingNatProdFun t p ∂(μC.prod ρ) = stationaryHittingMean hM t u
  rw [show hittingNatProdFun (V := V) t = fun p : (ℕ → V) × V ↦
      ∑ v : V, (hittingTimeGeNat t v p.1 : ℝ) * (if p.2 = v then (1 : ℝ) else 0) from
    funext (hittingNatProdFun_eq_sum t),
    integral_finsetSum Finset.univ fun v _ ↦ integrable_hittingNat_term_prod hM hIrr t u v,
    stationaryHittingMean_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_prod_mul (f := fun w : ℕ → V ↦ (hittingTimeGeNat t v w : ℝ))
    (g := fun x : V ↦ if x = v then (1 : ℝ) else 0)]
  congr 1
  · rw [meanHittingTimeReal_def, hittingLaw_def,
      integral_map (measurable_hittingTimeGeNat t v).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
  · have hind_eq : (fun x : V ↦ if x = v then (1 : ℝ) else 0) = ({v} : Set V).indicator 1 := by
      ext x; simp [Set.indicator_apply]
    rw [hind_eq, integral_indicator_one (measurableSet_singleton v), measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v)]
    exact (isProbDist_stationaryDetProb hM hIrr).toReal_toPMF_apply v

/-- Integrability of `(((hittingAfter C {X ω} t ω).untopD 0 : ℕ) : ℝ)` for any realization `C` of
the Markov chain started at `u` and an independent stationary target `X`. -/
theorem integrable_hittingAfter_indep_stationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u : V) {C : ℕ → Ω → V} {X : Ω → V}
    (hC : HasLaw (fun ω n ↦ C n ω)
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)) P)
    (hX : HasLaw X (isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure P)
    (hInd : IndepFun (fun ω n ↦ C n ω) X P) :
    Integrable (fun ω ↦ (((hittingAfter C {X ω} t ω).untopD 0 : ℕ) : ℝ)) P := by
  rw [hittingAfter_eq_hittingNatProdFun_comp C X t]
  exact ((indepFun_iff_hasLaw_prodMk_prod hC hX).mp hInd).integrable_comp
    (integrable_hittingTimeGeNat_prod_stationary hM hIrr t u)

/-- General random-variable expectation formula: for any realization `C` of the Markov chain
started at `u` and an independent stationary target `X` on a probability space `(Ω, P)`,
`∫ ω, (((hittingAfter C {X ω} t ω).untopD 0 : ℕ) : ℝ) ∂P = stationaryHittingMean hM t u`. -/
theorem integral_hittingAfter_indep_stationary_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u : V) {C : ℕ → Ω → V} {X : Ω → V}
    (hC : HasLaw (fun ω n ↦ C n ω)
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)) P)
    (hX : HasLaw X (isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure P)
    (hInd : IndepFun (fun ω n ↦ C n ω) X P) :
    ∫ ω, (((hittingAfter C {X ω} t ω).untopD 0 : ℕ) : ℝ) ∂P = stationaryHittingMean hM t u := by
  have hmeas : Measurable (hittingNatProdFun (V := V) t) := by
    rw [show hittingNatProdFun (V := V) t = fun p : (ℕ → V) × V ↦
        ∑ v : V, (hittingTimeGeNat t v p.1 : ℝ) * (if p.2 = v then (1 : ℝ) else 0) from
      funext (hittingNatProdFun_eq_sum t)]
    refine Finset.measurable_sum Finset.univ fun v _ ↦ ?_
    exact ((measurable_of_countable _).comp
        ((measurable_hittingTimeGeNat t v).comp measurable_fst)).mul
      (Measurable.ite ((measurableSet_singleton v).preimage measurable_snd)
        measurable_const measurable_const)
  rw [hittingAfter_eq_hittingNatProdFun_comp C X t,
    ((indepFun_iff_hasLaw_prodMk_prod hC hX).mp hInd).integral_comp hmeas.aestronglyMeasurable]
  exact integral_hittingTimeGeNat_prod_stationary_eq hM hIrr t u

private lemma meanHittingTimeReal_one_self_mul_stationaryDetProb_eq_one {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u : V) :
    meanHittingTimeReal hM 1 u u * stationaryDetProb M u = 1 := by
  have : Nonempty V := ⟨u⟩
  let κ := transitionKernel hM
  have hirrK : κ.IsIrreducible Measure.count := (isIrreducible_transitionKernel_iff hM).mpr hIrr
  have hkac : κ.meanReturnTime u =
      ((isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure {u})⁻¹ :=
    Kernel.Invariant.meanReturnTime_eq_inv_apply_singleton
      (invariant_probVecMeasure_stationaryDetProb hM hIrr) u
  have hsing : (isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure {u} =
      ENNReal.ofReal (stationaryDetProb M u) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u), IsProbDist.toPMF_apply]
  have hmean : meanHittingTimeReal hM 1 u u = (stationaryDetProb M u)⁻¹ := by
    rw [meanHittingTimeReal_one_self_eq_toReal_meanReturnTime hM hIrr u, hkac, hsing,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (stationaryDetProb_pos hM hIrr u).le]
  rw [hmean]
  exact inv_mul_cancel₀ (stationaryDetProb_pos hM hIrr u).ne'

private lemma meanHittingTimeReal_zero_eq_one_of_ne {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) {u v : V} (huv : v ≠ u) :
    meanHittingTimeReal hM 0 u v = meanHittingTimeReal hM 1 u v := by
  have hae : (fun ω : ℕ → V ↦ hittingTimeGeNat 0 v ω) =ᵐ[
      markovChainLaw (Measure.dirac u) (transitionKernel hM)]
      fun ω : ℕ → V ↦ hittingTimeGeNat 1 v ω := by
    filter_upwards [(transitionKernel hM).ae_eval_zero_eq_self u] with ω hω0
    have hnot : ω 0 ∉ ({v} : Set V) := by rw [hω0, Set.mem_singleton_iff]; exact huv.symm
    rw [hittingTimeGeNat_def, hittingTimeGeNat_def, hittingTimeGe_def, hittingTimeGe_def,
      hittingAfter_zero_eq_one_of_notMem hnot]
  rw [meanHittingTimeReal_def, meanHittingTimeReal_def, hittingLaw_def, hittingLaw_def,
    Measure.map_congr hae]

/-- Identity $\mathbb{E}_u[\tau_X^{\ge 1}] = 1 + \mathbb{E}_u[\tau_X^{\ge 0}]$, proved via Kac's
return-time formula. -/
theorem stationaryHittingMean_one_eq_one_add_zero {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u : V) :
    stationaryHittingMean hM 1 u = 1 + stationaryHittingMean hM 0 u := by
  have h00 : meanHittingTimeReal hM 0 u u = 0 := by
    rw [meanHittingTimeReal_def, hittingLaw_zero_self, integral_dirac, Nat.cast_zero]
  rw [stationaryHittingMean_def, stationaryHittingMean_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase Finset.univ
      (fun v ↦ meanHittingTimeReal hM 0 u v * stationaryDetProb M v) (Finset.mem_univ u),
    meanHittingTimeReal_one_self_mul_stationaryDetProb_eq_one hM hIrr u, h00, zero_mul, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun v hv ↦ by
    rw [meanHittingTimeReal_zero_eq_one_of_ne hM (Finset.mem_erase.mp hv).1]

/-- Constancy of `stationaryHittingMean hM 0 u` in the starting state `u`. -/
theorem stationaryHittingMean_zero_eq_const {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u w : V) :
    stationaryHittingMean hM 0 u = stationaryHittingMean hM 0 w := by
  have hu := stationaryHittingMean_one_eq_one_add_zero hM hIrr u
  have hw := stationaryHittingMean_one_eq_one_add_zero hM hIrr w
  linarith [stationaryHittingMean_one_eq_const hM hIrr u w]

private lemma meanHittingTimeReal_eq_add_sum_pow {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u v : V) :
    meanHittingTimeReal hM t u v =
      (t : ℝ) + ∑ w : V, (M ^ t) u w * meanHittingTimeReal hM 0 w v := by
  rw [meanHittingTimeReal_eq_tsum hM hIrr t u v,
    ← (summable_natCast_mul_hittingLaw hM hIrr t u v).sum_add_tsum_nat_add t]
  have hinit : ∑ i ∈ Finset.range t, (i : ℝ) * (hittingLaw hM t u v).real {i} = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [measureReal_def, hittingLaw_apply_eq_zero_of_lt hM hIrr (Finset.mem_range.mp hi) u v]
      simp
  have hterm : (fun k : ℕ ↦ ((k + t : ℕ) : ℝ) * (hittingLaw hM t u v).real {k + t}) =
      fun k : ℕ ↦ ∑ w : V, (M ^ t) u w *
        ((t : ℝ) * (hittingLaw hM 0 w v).real {k} + (k : ℝ) * (hittingLaw hM 0 w v).real {k}) := by
    ext k
    rw [add_comm k t, hittingLaw_add_apply_singleton hM hIrr t k u v, Nat.cast_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have hterm_sum : ∀ w : V, Summable (fun k : ℕ ↦ (M ^ t) u w *
      ((t : ℝ) * (hittingLaw hM 0 w v).real {k} + (k : ℝ) * (hittingLaw hM 0 w v).real {k})) :=
    fun w ↦ (((hasSum_hittingLaw_real_singleton hM 0 w v).summable.mul_left (t : ℝ)).add
      (summable_natCast_mul_hittingLaw hM hIrr 0 w v)).mul_left ((M ^ t) u w)
  rw [hinit, zero_add, hterm, Summable.tsum_finsetSum fun w _ ↦ hterm_sum w]
  have hsplit : ∀ w : V, (∑' k : ℕ, (M ^ t) u w *
        ((t : ℝ) * (hittingLaw hM 0 w v).real {k} + (k : ℝ) * (hittingLaw hM 0 w v).real {k})) =
      (M ^ t) u w * (t : ℝ) + (M ^ t) u w * meanHittingTimeReal hM 0 w v := fun w ↦ by
    rw [tsum_mul_left,
      ((hasSum_hittingLaw_real_singleton hM 0 w v).summable.mul_left (t : ℝ)).tsum_add
        (summable_natCast_mul_hittingLaw hM hIrr 0 w v),
      tsum_mul_left, (hasSum_hittingLaw_real_singleton hM 0 w v).tsum_eq, mul_one,
      ← meanHittingTimeReal_eq_tsum hM hIrr 0 w v, mul_add]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul,
    (isStochasticMatrix_pow hM t).row_sum u, one_mul]

/-- Shift formula for the time-`t` weighted hitting sum: for all `t : ℕ` and `u : V`,
`kemenyWeightedSum hM t u = detPartitionSum M * (t : ℝ) + kemenyWeightedSum hM 0 u`. -/
theorem kemenyWeightedSum_eq_mul_add_zero {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u : V) :
    kemenyWeightedSum hM t u = detPartitionSum M * (t : ℝ) + kemenyWeightedSum hM 0 u := by
  have hQ0_const : ∀ w : V, kemenyWeightedSum hM 0 w = kemenyWeightedSum hM 0 u := fun w ↦ by
    rw [kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr 0 w,
      kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr 0 u,
      stationaryHittingMean_zero_eq_const hM hIrr w u]
  rw [kemenyWeightedSum_def]
  simp_rw [meanHittingTimeReal_eq_add_sum_pow hM hIrr t u, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← detPartitionSum_def]
  congr 1
  · ring
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ w : V, ∑ v : V, (M ^ t) u w * meanHittingTimeReal hM 0 w v *
        stationaryDetMeasure M v = (M ^ t) u w * kemenyWeightedSum hM 0 u := fun w ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← kemenyWeightedSum_def, hQ0_const w]
    rw [Finset.sum_congr rfl fun w _ ↦ hinner w, ← Finset.sum_mul,
      (isStochasticMatrix_pow hM t).row_sum u, one_mul]

/-- Shift formula for `stationaryHittingMean`: for all `t : ℕ` and `u : V`,
`stationaryHittingMean hM t u = (t : ℝ) + stationaryHittingMean hM 0 u`. -/
theorem stationaryHittingMean_eq_add_zero {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u : V) :
    stationaryHittingMean hM t u = (t : ℝ) + stationaryHittingMean hM 0 u := by
  have : Nonempty V := ⟨u⟩
  have hQ := kemenyWeightedSum_eq_mul_add_zero hM hIrr t u
  rw [kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr t u,
    kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr 0 u, ← mul_add] at hQ
  exact mul_left_cancel₀ (detPartitionSum_pos hM hIrr).ne' hQ

/-- Constancy of `kemenyWeightedSum hM t u` in the starting state `u` for every `t : ℕ`. -/
theorem kemenyWeightedSum_eq_const {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u w : V) :
    kemenyWeightedSum hM t u = kemenyWeightedSum hM t w := by
  rw [kemenyWeightedSum_eq_mul_add_zero hM hIrr t u,
    kemenyWeightedSum_eq_mul_add_zero hM hIrr t w,
    kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr 0 u,
    kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr 0 w,
    stationaryHittingMean_zero_eq_const hM hIrr u w]

/-- Constancy of `stationaryHittingMean hM t u` in the starting state `u` for every `t : ℕ`. -/
theorem stationaryHittingMean_eq_const {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u w : V) :
    stationaryHittingMean hM t u = stationaryHittingMean hM t w := by
  rw [stationaryHittingMean_eq_add_zero hM hIrr t u,
    stationaryHittingMean_eq_add_zero hM hIrr t w,
    stationaryHittingMean_zero_eq_const hM hIrr u w]

/-- Constancy across arbitrary realizations: for any `t : ℕ` and any two realizations `(C₁, X₁)` on
`(Ω₁, P₁)` started at `u` and `(C₂, X₂)` on `(Ω₂, P₂)` started at `w`, each with an independent
stationary target, the expected hitting times coincide. -/
theorem integral_hittingAfter_indep_stationary_eq_const {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u w : V)
    {C₁ : ℕ → Ω₁ → V} {X₁ : Ω₁ → V} {C₂ : ℕ → Ω₂ → V} {X₂ : Ω₂ → V}
    (hC₁ : HasLaw (fun ω n ↦ C₁ n ω)
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)) P₁)
    (hX₁ : HasLaw X₁ (isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure P₁)
    (hInd₁ : IndepFun (fun ω n ↦ C₁ n ω) X₁ P₁)
    (hC₂ : HasLaw (fun ω n ↦ C₂ n ω)
      (markovChainLaw (Measure.dirac w) (transitionKernel hM)) P₂)
    (hX₂ : HasLaw X₂ (isProbDist_stationaryDetProb hM hIrr).toPMF.toMeasure P₂)
    (hInd₂ : IndepFun (fun ω n ↦ C₂ n ω) X₂ P₂) :
    ∫ ω, (((hittingAfter C₁ {X₁ ω} t ω).untopD 0 : ℕ) : ℝ) ∂P₁ =
      ∫ ω, (((hittingAfter C₂ {X₂ ω} t ω).untopD 0 : ℕ) : ℝ) ∂P₂ := by
  rw [integral_hittingAfter_indep_stationary_eq hM hIrr t u hC₁ hX₁ hInd₁,
    integral_hittingAfter_indep_stationary_eq hM hIrr t w hC₂ hX₂ hInd₂,
    stationaryHittingMean_eq_const hM hIrr t u w]

end KemenyConstancy

end Papers.arxiv_2510_26207
