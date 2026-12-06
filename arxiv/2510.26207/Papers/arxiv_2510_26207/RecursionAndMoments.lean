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

public import Papers.arxiv_2510_26207.FunctionalKemeny

import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Adjugate Recursion, Falling Factorial Moments, and Variance Identities (`arXiv:2510.26207`)

Formalizes Corollary `\label{cor:basic}`, Section 2.1, and Section 2.2 from Luis Fredes and
Jean-François Marckert, *A combinatorial perspective on the Kemeny constant and more*
(`Main.tex`, lines 460–525):

1. **Adjugate identity**: defines `adjugateOneSubPoly`
   for entries of $\mathrm{Adj}(\mathrm{Id}_d - X\mathsf{M})$, bounds its degree by
   $|V| - 1$, proves
   $G_{u,v}^{\ge 0}(x) \pi_v(x) = [\mathrm{Adj}(\mathrm{Id}_d - x\mathsf{M})]_{u,v}$
   on $B(0, 1)$, and extends it analytically to `Metric.ball 0 (hittingOpenRadius hM hIrr)` and
   `Metric.closedBall 0 (hittingClosedRadius hM hIrr)`.
2. **Hitting-law linear recursion (Section 2.1)**: expands the Cauchy product power series of
   $G_{u,v}^{\ge t} \pi_v$, equates the $t = 0$ Cauchy coefficients with those of
   `adjugateOneSubPoly`, deduces vanishing for $m \ge |V|$, and derives the finite-order linear
   recursion `hittingLaw_zero_eq_neg_sum_recursion`.
3. **Falling factorial moments**: establishes integrability of descending
   factorials under `hittingLaw` and on path space, and proves
   $(G_{u,v}^{\ge t})^{(n)}(1) = \mathbb{E}_u[\mathrm{Fac}_n(\tau_v^{\ge t})]$ for all
   $n, t \in \mathbb{N}$.
4. **Repaired Leibniz identity and Corollary `\label{cor:1}`**: proves the
   Leibniz expansion of $(\mathbf{K}_u^{\ge 1})^{(n)}(1)$, derives `\label{eq:qgt}` in complex and
   real polynomial forms, and specializes to $n = 1$ to recover Kemeny's constancy theorem
   (`kemenyWeightedSum_one_eq_const_of_cor1`).
5. **Higher-degree identity ($n \ge |V| + 1$)**: equates the $s = 0$ factorial moment sum with the
   negated $1 \le s \le |V| - 1$ tail sum for each starting state $u$, in hitting-law, stationary,
   and `(HasLaw, IndepFun)` expectation forms.
6. **Variance identity**: defines `stationaryHittingVar`,
   proves $L^2$ membership and arbitrary-realization invariance, establishes `\label{eq:efdqs}` for
   $|V| \ge 3$, shows existence of the $u$-independent combination $\mathfrak{C}$, and proves the
   max–min variance spread identity `sup_stationaryHittingVar_sub_inf_eq`.

## Main declarations

* `adjugateOneSubPoly`, `adjugateOneSubPoly_def`,
  `adjugateOneSubPoly_eval`, `adjugateOneSubPoly_aeval`,
  `adjugateOneSubPoly_diag`, `natDegree_adjugateOneSubPoly_le`,
  `hittingPgf_mul_minorDetC_eq_adjugate_of_norm_lt_one`,
  `hittingPgf_mul_minorDetC_eq_adjugate_hittingOpenRadius`,
  `hittingPgf_mul_minorDetC_eq_adjugate_hittingClosedRadius`,
  `matrix_hittingPgf_mul_minorDetC_eq_adjugate_of_norm_lt_one`,
  `matrix_hittingPgf_mul_minorDetC_eq_adjugate`.
* `hasFPowerSeriesOnBall_hittingPgf_mul_minorDetC`,
  `hittingPgf_mul_minorDetC_coeff_eq`,
  `hittingPgf_mul_minorDetC_coeff_iteratedDeriv_eq`,
  `sum_hittingLaw_zero_mul_coeff_eq_zero_of_card_le`,
  `sum_hittingLaw_zero_mul_iteratedDeriv_eq_zero_of_card_le`,
  `hittingLaw_zero_eq_neg_sum_recursion`.
* `integrable_descFactorial_hittingLaw`,
  `integrable_descFactorial_hittingTimeGeNat`,
  `iteratedDeriv_hittingPgf_eq_integral_descFactorial`,
  `re_iteratedDeriv_hittingPgf_eq_integral_descFactorial`,
  `iteratedDeriv_hittingPgf_eq_integral_descFactorial_hittingTimeGeNat`.
* `iteratedDeriv_kemenySeries_one_eq_leibniz`,
  `iteratedDeriv_kemenySeries_one_div_factorial_eq`,
  `iteratedDeriv_id_mul_kemenyPoly_one_div_factorial_eq`,
  `deriv_id_mul_kemenyPoly_one_eq`,
  `kemenyWeightedSum_one_eq_const_of_cor1`.
* `integrable_descFactorial_hittingAfter_indep_stationary`,
  `integral_descFactorial_hittingAfter_indep_stationary_eq`,
  `sum_descFactorial_hittingLaw_eq_neg_sum`,
  `detPartitionSum_mul_sum_stationaryDetProb_descFactorial_eq_neg_sum`,
  `detPartitionSum_mul_integral_descFactorial_eq_neg_sum`.
* `stationaryHittingVar`, `stationaryHittingVar_def`,
  `memLp_two_hittingTimeGeNat_prod_stationary`,
  `stationaryHittingVar_eq_descFactorial`,
  `variance_hittingAfter_indep_stationary_eq`,
  `iteratedDeriv_two_id_mul_kemenyPoly_one_eq`,
  `exists_const_stationaryHittingVar_add`,
  `sup_stationaryHittingVar_sub_inf_eq`.

## Source correspondence

Corresponds to `Main.tex` (lines 460–525):
* Corollary `\label{cor:basic}`: `adjugateOneSubPoly`, `natDegree_adjugateOneSubPoly_le`,
  `hittingPgf_mul_minorDetC_eq_adjugate_*`, `matrix_hittingPgf_mul_minorDetC_eq_adjugate*`.
* Section 2.1 linear recursion Lemma: `hasFPowerSeriesOnBall_hittingPgf_mul_minorDetC`,
  `hittingPgf_mul_minorDetC_coeff_eq`, `sum_hittingLaw_zero_mul_coeff_eq_zero_of_card_le`,
  `hittingLaw_zero_eq_neg_sum_recursion`.
* Equation `\label{eq:fac}`: `integrable_descFactorial_hittingLaw`,
  `integrable_descFactorial_hittingTimeGeNat`, `iteratedDeriv_hittingPgf_eq_integral_descFactorial`.
* Repaired Leibniz identity and Corollary `\label{cor:1}`:
  `iteratedDeriv_kemenySeries_one_eq_leibniz`, `iteratedDeriv_kemenySeries_one_div_factorial_eq`,
  `iteratedDeriv_id_mul_kemenyPoly_one_div_factorial_eq`, `deriv_id_mul_kemenyPoly_one_eq`,
  `kemenyWeightedSum_one_eq_const_of_cor1`.
* Higher-degree identity ($n \ge |V| + 1$): `sum_descFactorial_hittingLaw_eq_neg_sum`,
  `detPartitionSum_mul_sum_stationaryDetProb_descFactorial_eq_neg_sum`,
  `detPartitionSum_mul_integral_descFactorial_eq_neg_sum`.
* Variance Remark: `stationaryHittingVar`,
  `memLp_two_hittingTimeGeNat_prod_stationary`, `variance_hittingAfter_indep_stationary_eq`,
  `iteratedDeriv_two_id_mul_kemenyPoly_one_eq`, `exists_const_stationaryHittingVar_add`,
  `sup_stationaryHittingVar_sub_inf_eq`.

## Formalization Notes

* Line 472 states $\deg \pi_v = |V| - 1$, whereas in general $\deg \pi_v \le |V| - 1$
  (`natDegree_minorDetPoly_le`).
* Line 493 omits the outer sum $\sum_{v \in V}$ in the Leibniz identity (which is restored in
  `\label{cor:1}` / `\label{eq:qgt}`); the corrected sum is formalized in
  `iteratedDeriv_kemenySeries_one_eq_leibniz`.
* Line 507 states $\deg \mathbf{K}^{\ge 1} = |V|$, whereas in general
  $\deg \mathbf{K}^{\ge 1} \le |V|$ (since $\deg \mathbf{K}^{\ge 0} \le |V| - 1$).
* Lines 509–511 claim $u$-independence of the $n \ge |V| + 1$ factorial moment identity, whereas
  both sides depend on $u$ in general; `sum_descFactorial_hittingLaw_eq_neg_sum` establishes the
  identity pointwise in $u$.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2510_26207

/-! ### 1. Adjugate polynomial and Corollary `\label{cor:basic}` -/

section AdjugatePolynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma natDegree_prod_le_of_le_one {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Polynomial R) (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (∏ i ∈ s, f i).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, add_comm]
    exact (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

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

/-- The `(u, v)` entry of the adjugate polynomial matrix $\mathrm{Adj}(\mathrm{Id}_d - X\mathsf{M})$
over $\mathbb{R}[X]$. -/
noncomputable def adjugateOneSubPoly (M : Matrix V V ℝ) (u v : V) : Polynomial ℝ :=
  ((1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C).adjugate u v

/-- Unfolding formula for `adjugateOneSubPoly`. -/
theorem adjugateOneSubPoly_def (M : Matrix V V ℝ) (u v : V) :
    adjugateOneSubPoly M u v =
      ((1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C).adjugate u v := rfl

/-- Evaluating `adjugateOneSubPoly M u v` at a real scalar `x` yields
`(1 - x • M).adjugate u v`. -/
@[simp, grind =]
theorem adjugateOneSubPoly_eval (M : Matrix V V ℝ) (u v : V) (x : ℝ) :
    (adjugateOneSubPoly M u v).eval x = (1 - x • M).adjugate u v := by
  let P : Matrix V V ℝ[X] := (1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C
  have hadj := (Polynomial.evalRingHom x).map_adjugate P
  have hentry := congrFun (congrFun hadj u) v
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.mapMatrix_apply,
    Polynomial.coe_evalRingHom] at hentry
  rw [adjugateOneSubPoly_def, hentry]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [P, hij, mul_comm x]

/-- Evaluating `adjugateOneSubPoly M u v` at a complex scalar `z` via `Polynomial.aeval` yields
`(1 - z • M.map Complex.ofReal).adjugate u v`. -/
@[simp, grind =]
theorem adjugateOneSubPoly_aeval (M : Matrix V V ℝ) (u v : V) (z : ℂ) :
    Polynomial.aeval z (adjugateOneSubPoly M u v) =
      (1 - z • M.map Complex.ofReal).adjugate u v := by
  let P : Matrix V V ℝ[X] := (1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C
  have hadj := (Polynomial.aeval z).map_adjugate P
  have hentry := congrFun (congrFun hadj u) v
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, AlgHom.mapMatrix_apply] at hentry
  rw [adjugateOneSubPoly_def, hentry]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [P, hij, mul_comm z]

/-- Diagonal entries of `adjugateOneSubPoly M` agree with `minorDetPoly M`. -/
theorem adjugateOneSubPoly_diag (M : Matrix V V ℝ) (v : V) :
    adjugateOneSubPoly M v v = minorDetPoly M v := by
  rw [adjugateOneSubPoly_def, adjugate_one_sub_smul_diag_poly]

/-- Each entry of `adjugateOneSubPoly M` has degree at most `Fintype.card V - 1`. -/
theorem natDegree_adjugateOneSubPoly_le (M : Matrix V V ℝ) (u v : V) :
    (adjugateOneSubPoly M u v).natDegree ≤ Fintype.card V - 1 := by
  rw [adjugateOneSubPoly_def, Matrix.adjugate_apply, Matrix.det_apply']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  let A : Matrix V V ℝ[X] := (1 : Matrix V V ℝ[X]) - (Polynomial.X : ℝ[X]) • M.map Polynomial.C
  have hsign : (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) *
      ∏ i : V, (A.updateRow v (Pi.single u 1)) (σ i) i).natDegree ≤
      (∏ i : V, (A.updateRow v (Pi.single u 1)) (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsign.trans ?_
  let j₀ : V := σ.symm v
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i : V ↦ (A.updateRow v (Pi.single u 1)) (σ i) i) (Finset.mem_univ j₀)]
  have hrow_val : (A.updateRow v (Pi.single u 1)) (σ j₀) j₀ =
      (Pi.single u (1 : ℝ[X]) : V → ℝ[X]) j₀ := by
    have hj : σ j₀ = v := σ.apply_symm_apply v
    rw [hj, Matrix.updateRow_self]
  have hrow_deg : ((A.updateRow v (Pi.single u 1)) (σ j₀) j₀).natDegree = 0 := by
    rw [hrow_val]
    by_cases h : j₀ = u <;> simp [h]
  have hrest_deg : (∏ i ∈ Finset.univ.erase j₀,
      (A.updateRow v (Pi.single u 1)) (σ i) i).natDegree ≤
      (Finset.univ.erase j₀).card := by
    refine natDegree_prod_le_of_le_one _ _ fun i hi ↦ ?_
    have hne : σ i ≠ v := fun h ↦
      (Finset.mem_erase.mp hi).1 (σ.injective (h.trans (σ.apply_symm_apply v).symm))
    rw [Matrix.updateRow_ne hne]
    by_cases hij : σ i = i
    · simp only [A, Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
    · simp only [A, Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, zero_sub, Polynomial.natDegree_neg]
      exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hcard : (Finset.univ.erase j₀).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  exact (Polynomial.natDegree_mul_le).trans (by omega)

section AdjugateIdentity

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- On the open unit disc `Metric.ball (0 : ℂ) 1`, `hittingPgf hM 0 u v x * minorDetC M v x`
equals `(1 - x • M.map Complex.ofReal).adjugate u v`. -/
theorem hittingPgf_mul_minorDetC_eq_adjugate_of_norm_lt_one {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    hittingPgf hM 0 u v x * minorDetC M v x =
      (1 - x • M.map Complex.ofReal).adjugate u v := by
  have hdet0 : (1 - x • M.map Complex.ofReal).det ≠ 0 :=
    det_one_sub_smul_ne_zero_of_norm_lt_one hM hx
  have hess := hittingPgf_mul_minorDetC_div_det_eq_inv hM hIrr u v hx
  have hinv : ((1 - x • M.map Complex.ofReal)⁻¹) u v =
      (1 - x • M.map Complex.ofReal).det⁻¹ * (1 - x • M.map Complex.ofReal).adjugate u v := by
    rw [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hdet0), Matrix.smul_apply, smul_eq_mul,
      Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  rw [hinv] at hess
  have heq := congrArg ((1 - x • M.map Complex.ofReal).det * ·) hess
  field_simp [hdet0] at heq ⊢
  exact heq

/-- Analytic continuation of `hittingPgf_mul_minorDetC_eq_adjugate_of_norm_lt_one` to
`Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`. -/
theorem hittingPgf_mul_minorDetC_eq_adjugate_hittingOpenRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (u v : V) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    hittingPgf hM 0 u v x * minorDetC M v x =
      (1 - x • M.map Complex.ofReal).adjugate u v := by
  have hR_pos : 0 < hittingOpenRadius hM hIrr :=
    zero_lt_one.trans (one_lt_hittingOpenRadius hM hIrr)
  have hAnalL : AnalyticOnNhd ℂ (fun z : ℂ ↦ hittingPgf hM 0 u v z * minorDetC M v z)
      (Metric.ball 0 (hittingOpenRadius hM hIrr)) :=
    (analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr 0 u v).mul
      ((analyticOnNhd_minorDetC M v).mono (Set.subset_univ _))
  have hAnalR : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).adjugate u v)
      (Metric.ball 0 (hittingOpenRadius hM hIrr)) := by
    have heq : (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).adjugate u v) =
        fun z : ℂ ↦ Polynomial.aeval z (adjugateOneSubPoly M u v) :=
      funext fun z ↦ (adjugateOneSubPoly_aeval M u v z).symm
    rw [heq]
    exact (analyticOnNhd_aeval_polynomial (adjugateOneSubPoly M u v)).mono (Set.subset_univ _)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
      hittingPgf hM 0 u v z * minorDetC M v z =
        (1 - z • M.map Complex.ofReal).adjugate u v := by
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ),
        hittingPgf hM 0 u v z * minorDetC M v z =
          (1 - z • M.map Complex.ofReal).adjugate u v := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      exact hittingPgf_mul_minorDetC_eq_adjugate_of_norm_lt_one hM hIrr u v hz
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  exact hAnalL.eqOn_of_preconnected_of_frequently_eq hAnalR
    (convex_ball (0 : ℂ) (hittingOpenRadius hM hIrr)).isPreconnected
    (Metric.mem_ball_self hR_pos) hfreq hx

/-- On the closed disc `Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)`,
`hittingPgf hM 0 u v x * minorDetC M v x` equals `(1 - x • M.map Complex.ofReal).adjugate u v`. -/
theorem hittingPgf_mul_minorDetC_eq_adjugate_hittingClosedRadius {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (u v : V) {x : ℂ}
    (hx : x ∈ Metric.closedBall (0 : ℂ) (hittingClosedRadius hM hIrr)) :
    hittingPgf hM 0 u v x * minorDetC M v x =
      (1 - x • M.map Complex.ofReal).adjugate u v :=
  hittingPgf_mul_minorDetC_eq_adjugate_hittingOpenRadius hM hIrr u v
    (Metric.closedBall_subset_ball (hittingClosedRadius_lt_hittingOpenRadius hM hIrr) hx)

/-- Matrix form on `Metric.ball (0 : ℂ) 1`: the matrix `(G_{u,v}^{\ge 0}(x) \pi_v(x))_{u,v}`
equals `(1 - x • M.map Complex.ofReal).adjugate`. -/
theorem matrix_hittingPgf_mul_minorDetC_eq_adjugate_of_norm_lt_one {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    Matrix.of (fun u v : V ↦ hittingPgf hM 0 u v x * minorDetC M v x) =
      (1 - x • M.map Complex.ofReal).adjugate := by
  ext u v
  exact hittingPgf_mul_minorDetC_eq_adjugate_of_norm_lt_one hM hIrr u v hx

/-- Matrix form on `Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`: the matrix
`(G_{u,v}^{\ge 0}(x) \pi_v(x))_{u,v}` equals `(1 - x • M.map Complex.ofReal).adjugate`. -/
theorem matrix_hittingPgf_mul_minorDetC_eq_adjugate {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] {x : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)) :
    Matrix.of (fun u v : V ↦ hittingPgf hM 0 u v x * minorDetC M v x) =
      (1 - x • M.map Complex.ofReal).adjugate := by
  ext u v
  exact hittingPgf_mul_minorDetC_eq_adjugate_hittingOpenRadius hM hIrr u v hx

end AdjugateIdentity

end AdjugatePolynomial

/-! ### 2. Section 2.1: Cauchy-product coefficients and hitting-law linear recursion -/

section LinearRecursion

private lemma minorDetC_eq_sum_Iic {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (v : V) (z : ℂ) :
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

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Formal power series expansion of `z ↦ hittingPgf hM t u v z * minorDetC M v z` on the open
disc `Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr)`. -/
theorem hasFPowerSeriesOnBall_hittingPgf_mul_minorDetC {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] (t : ℕ) (u v : V) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ hittingPgf hM t u v z * minorDetC M v z)
      (.ofScalars ℂ fun m ↦
        ((∑ s ∈ Finset.Iic (min m (Fintype.card V - 1)),
          (hittingLaw hM t u v).real {m - s} * (minorDetPoly M v).coeff s : ℝ) : ℂ))
      0 (ENNReal.ofReal (hittingOpenRadius hM hIrr)) := by
  let R := hittingOpenRadius hM hIrr
  have hR_pos : 0 < R := zero_lt_one.trans (one_lt_hittingOpenRadius hM hIrr)
  let c : ℕ → ℝ := fun m ↦ ∑ s ∈ Finset.Iic (min m (Fintype.card V - 1)),
    (hittingLaw hM t u v).real {m - s} * (minorDetPoly M v).coeff s
  have hc_eq : ∀ m : ℕ, c m = ∑ s ∈ Finset.Iic (Fintype.card V - 1),
      if s ≤ m then (hittingLaw hM t u v).real {m - s} * (minorDetPoly M v).coeff s else 0 :=
    fun m ↦ by
      have hfilter : Finset.Iic (min m (Fintype.card V - 1)) =
          (Finset.Iic (Fintype.card V - 1)).filter (· ≤ m) := by
        ext s; simp only [Finset.mem_Iic, Finset.mem_filter, le_min_iff, and_comm]
      dsimp [c]
      rw [hfilter, Finset.sum_filter]
  let q := FormalMultilinearSeries.ofScalars ℂ fun m ↦ (c m : ℂ)
  have hrad : ENNReal.ofReal R ≤ q.radius := by
    have hsum_abs : Summable (fun m : ℕ ↦ ‖q m‖ * R ^ m) := by
      let g : ℕ → ℕ → ℝ := fun s m ↦
        if s ≤ m then (hittingLaw hM t u v).real {m - s} * |(minorDetPoly M v).coeff s| * R ^ m
        else 0
      have hg_sum : ∀ s : ℕ, Summable (g s) := fun s ↦ by
        have hbase : Summable (fun k : ℕ ↦
            (hittingLaw hM t u v).real {k} * |(minorDetPoly M v).coeff s| * R ^ (k + s)) :=
          ((summable_hittingLaw_mul_pow_hittingOpenRadius hM hIrr t u v).mul_left
            (|(minorDetPoly M v).coeff s| * R ^ s)).congr fun k ↦ by rw [pow_add]; ring
        refine ((add_left_injective s).summable_iff fun m hm ↦ ?_).mp ?_
        · have hnot : ¬ s ≤ m := fun hle ↦ hm ⟨m - s, by dsimp; omega⟩
          simp [g, hnot]
        · exact hbase.congr fun k ↦ by simp [g, add_comm k s]
      have htot : Summable (fun m : ℕ ↦ ∑ s ∈ Finset.Iic (Fintype.card V - 1), g s m) :=
        summable_sum fun s _ ↦ hg_sum s
      refine htot.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR_pos.le m))
        fun m ↦ ?_
      rw [show ‖q m‖ = |c m| by simp [q], hc_eq m]
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (pow_nonneg hR_pos.le m)).trans_eq ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hsm
      · rw [abs_mul, abs_of_nonneg measureReal_nonneg]; simp [g, hsm]
      · simp [g, hsm]
    have hr := q.le_radius_of_summable_norm (r := R.toNNReal)
      (hsum_abs.congr fun m ↦ by simp [Real.coe_toNNReal R hR_pos.le])
    simpa only [ENNReal.coe_nnreal_eq, Real.coe_toNNReal R hR_pos.le] using hr
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hR_pos, fun {z} hz ↦ ?_⟩
  have hterm : ∀ s : ℕ, HasSum (fun m : ℕ ↦
      if s ≤ m then ((hittingLaw hM t u v).real {m - s} : ℂ) *
        ((minorDetPoly M v).coeff s : ℂ) * z ^ m else 0)
      (hittingPgf hM t u v z * (((minorDetPoly M v).coeff s : ℂ) * z ^ s)) := fun s ↦ by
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
  have hsum_all := hasSum_sum (s := Finset.Iic (Fintype.card V - 1)) fun s _ ↦ hterm s
  rw [← Finset.mul_sum, ← minorDetC_eq_sum_Iic M v z] at hsum_all
  rw [zero_add]
  refine hsum_all.congr_fun fun m ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  change (c m : ℂ) * z ^ m = _
  rw [hc_eq m]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp [mul_comm]

/-- Cauchy-product coefficient extraction for $G_{u,v}^{\ge 0}(x) \pi_v(x)$ against
`adjugateOneSubPoly M u v`. -/
theorem hittingPgf_mul_minorDetC_coeff_eq {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u v : V) (m : ℕ) :
    ∑ s ∈ Finset.Iic (min m (Fintype.card V - 1)),
        (hittingLaw hM 0 u v).real {m - s} * (minorDetPoly M v).coeff s =
      (adjugateOneSubPoly M u v).coeff m := by
  have : Nonempty V := ⟨u⟩
  have hR_pos : 0 < hittingOpenRadius hM hIrr :=
    zero_lt_one.trans (one_lt_hittingOpenRadius hM hIrr)
  have h1 := (hasFPowerSeriesOnBall_hittingPgf_mul_minorDetC hM hIrr 0 u v).hasFPowerSeriesAt
  have h2 := (hasFPowerSeriesOnBall_aeval_polynomial (adjugateOneSubPoly M u v)).hasFPowerSeriesAt
  have hev : (fun z : ℂ ↦ hittingPgf hM 0 u v z * minorDetC M v z) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ Polynomial.aeval z (adjugateOneSubPoly M u v) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR_pos] with z hz
    rw [hittingPgf_mul_minorDetC_eq_adjugate_hittingOpenRadius hM hIrr u v hz,
      adjugateOneSubPoly_aeval]
  have hm := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p m fun _ ↦ (1 : ℂ))
    (h1.eq_formalMultilinearSeries_of_eventually h2 hev)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hm
  exact Complex.ofReal_inj.mp hm

/-- Cauchy-product coefficient extraction for $G_{u,v}^{\ge 0}(x) \pi_v(x)$ expressed via
`iteratedDeriv s (minorDet M v) 0 / s!`. -/
theorem hittingPgf_mul_minorDetC_coeff_iteratedDeriv_eq {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u v : V) (m : ℕ) :
    ∑ s ∈ Finset.Iic (min m (Fintype.card V - 1)),
        (hittingLaw hM 0 u v).real {m - s} *
          (iteratedDeriv s (minorDet M v) 0 / (s.factorial : ℝ)) =
      (adjugateOneSubPoly M u v).coeff m := by
  rw [← hittingPgf_mul_minorDetC_coeff_eq hM hIrr u v m]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [minorDetPoly_coeff_eq_iteratedDeriv]

/-- For `Fintype.card V ≤ m`, the Cauchy-product coefficient of $G_{u,v}^{\ge 0}(x) \pi_v(x)$
vanishes. -/
theorem sum_hittingLaw_zero_mul_coeff_eq_zero_of_card_le {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u v : V) {m : ℕ}
    (hm : Fintype.card V ≤ m) :
    ∑ s ∈ Finset.Iic (Fintype.card V - 1),
        (hittingLaw hM 0 u v).real {m - s} * (minorDetPoly M v).coeff s = 0 := by
  have : Nonempty V := ⟨u⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hmin : min m (Fintype.card V - 1) = Fintype.card V - 1 := Nat.min_eq_right (by omega)
  have hdeg : (adjugateOneSubPoly M u v).natDegree < m :=
    lt_of_le_of_lt (natDegree_adjugateOneSubPoly_le M u v) (by omega)
  rw [← hmin, hittingPgf_mul_minorDetC_coeff_eq hM hIrr u v m,
    Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]

/-- Derivative form of `sum_hittingLaw_zero_mul_coeff_eq_zero_of_card_le` for
`Fintype.card V ≤ m`. -/
theorem sum_hittingLaw_zero_mul_iteratedDeriv_eq_zero_of_card_le {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u v : V) {m : ℕ}
    (hm : Fintype.card V ≤ m) :
    ∑ s ∈ Finset.Iic (Fintype.card V - 1),
        (hittingLaw hM 0 u v).real {m - s} *
          (iteratedDeriv s (minorDet M v) 0 / (s.factorial : ℝ)) = 0 := by
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans
    (sum_hittingLaw_zero_mul_coeff_eq_zero_of_card_le hM hIrr u v hm)
  rw [minorDetPoly_coeff_eq_iteratedDeriv]

/-- Linear recursion for the `t = 0` hitting-time law: for `Fintype.card V - 1 < m`,
`(hittingLaw hM 0 u v).real {m}` is given by a fixed-order linear combination of earlier values
with coefficients `iteratedDeriv s (minorDet M v) 0 / s!`. -/
theorem hittingLaw_zero_eq_neg_sum_recursion {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u v : V) {m : ℕ} (hm : Fintype.card V - 1 < m) :
    (hittingLaw hM 0 u v).real {m} =
      -∑ s ∈ Finset.Icc 1 (Fintype.card V - 1),
        (hittingLaw hM 0 u v).real {m - s} *
          (iteratedDeriv s (minorDet M v) 0 / (s.factorial : ℝ)) := by
  have : Nonempty V := ⟨u⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have h0 := sum_hittingLaw_zero_mul_iteratedDeriv_eq_zero_of_card_le hM hIrr u v
    (by omega : Fintype.card V ≤ m)
  have hIic : Finset.Iic (Fintype.card V - 1) = insert 0 (Finset.Icc 1 (Fintype.card V - 1)) := by
    ext s; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIic, Finset.sum_insert (by simp)] at h0
  simp only [Nat.sub_zero, iteratedDeriv_zero, minorDet_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, mul_one] at h0
  exact eq_neg_iff_add_eq_zero.mpr h0

end LinearRecursion

/-! ### 3. Section 2.2: Falling factorial moments -/

section FactorialMoments

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma analyticAt_complexPgf_hittingLaw_one {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u v : V) :
    AnalyticAt ℂ (Combinatorics.Analytic.complexPgf (hittingLaw hM t u v)) 1 := by
  have : Nonempty V := ⟨u⟩
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    exact one_lt_hittingOpenRadius hM hIrr
  rw [show Combinatorics.Analytic.complexPgf (hittingLaw hM t u v) = hittingPgf hM t u v from
    (funext (hittingPgf_def hM t u v)).symm]
  exact analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr t u v 1 h1

/-- Every descending factorial moment `(k.descFactorial n : ℝ)` is integrable under
`hittingLaw hM t u v`. -/
theorem integrable_descFactorial_hittingLaw {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (n t : ℕ) (u v : V) :
    Integrable (fun k : ℕ ↦ (k.descFactorial n : ℝ)) (hittingLaw hM t u v) := by
  have hsum := (Combinatorics.Analytic.summable_descFactorial_complexPgf_of_analyticAt_one
    (analyticAt_complexPgf_hittingLaw_one hM hIrr t u v) n).1
  rw [← Measure.sum_smul_dirac (hittingLaw hM t u v)]
  refine integrable_sum_dirac (fun k ↦ measure_ne_top _ {k}) ?_
  refine hsum.congr fun k ↦ ?_
  rw [measureReal_def, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]

/-- On path space `ℕ → V`, the `n`-th descending factorial of `hittingTimeGeNat t v` is integrable
with respect to `markovChainLaw (Measure.dirac u) (transitionKernel hM)`. -/
theorem integrable_descFactorial_hittingTimeGeNat {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (n t : ℕ) (u v : V) :
    Integrable (fun ω : ℕ → V ↦ ((hittingTimeGeNat t v ω).descFactorial n : ℝ))
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)) := by
  have hint := integrable_descFactorial_hittingLaw hM hIrr n t u v
  rw [hittingLaw_def] at hint
  exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    (measurable_hittingTimeGeNat t v).aemeasurable).mp hint

/-- Real part of `iteratedDeriv n (hittingPgf hM t u v) 1` equals the `n`-th descending factorial
moment under `hittingLaw hM t u v`. -/
theorem re_iteratedDeriv_hittingPgf_eq_integral_descFactorial {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (n t : ℕ) (u v : V) :
    (iteratedDeriv n (hittingPgf hM t u v) 1).re =
      ∫ k : ℕ, (k.descFactorial n : ℝ) ∂(hittingLaw hM t u v) := by
  have h := (Combinatorics.Analytic.summable_descFactorial_complexPgf_of_analyticAt_one
    (analyticAt_complexPgf_hittingLaw_one hM hIrr t u v) n).2
  rw [show Combinatorics.Analytic.complexPgf (hittingLaw hM t u v) = hittingPgf hM t u v from
    (funext (hittingPgf_def hM t u v)).symm] at h
  rw [← h, integral_countable (integrable_descFactorial_hittingLaw hM hIrr n t u v)]
  exact tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm]

/-- Falling factorial moment formula: for all `n t : ℕ` and `u v : V`,
`iteratedDeriv n (hittingPgf hM t u v) 1` equals the complexified expectation of
`(k.descFactorial n : ℝ)` under `hittingLaw hM t u v`. -/
theorem iteratedDeriv_hittingPgf_eq_integral_descFactorial {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (n t : ℕ) (u v : V) :
    iteratedDeriv n (hittingPgf hM t u v) 1 =
      Complex.ofReal (∫ k : ℕ, (k.descFactorial n : ℝ) ∂(hittingLaw hM t u v)) := by
  have him : (iteratedDeriv n (hittingPgf hM t u v) 1).im = 0 := by
    have hreal : ∀ x : ℝ, (hittingPgf hM t u v (x : ℂ)).im = 0 := fun x ↦ by
      rw [hittingPgf_def, Combinatorics.Analytic.complexPgf_def]
      have heq : (fun k : ℕ ↦ (((hittingLaw hM t u v).real {k} : ℝ) : ℂ) * (x : ℂ) ^ k) =
          fun k : ℕ ↦ ((((hittingLaw hM t u v).real {k} * x ^ k : ℝ)) : ℂ) := by
        ext k; push_cast; rfl
      rw [heq]
      by_cases hs : Summable (fun k : ℕ ↦ (hittingLaw hM t u v).real {k} * x ^ k)
      · rw [← Complex.ofReal_tsum]; simp
      · have hns : ¬ Summable (fun k : ℕ ↦
            ((((hittingLaw hM t u v).real {k} * x ^ k : ℝ)) : ℂ)) := fun hc ↦
          hs (by simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
            Complex.reCLM.summable hc)
        rw [tsum_eq_zero_of_not_summable hns]; simp
    have han := analyticAt_complexPgf_hittingLaw_one hM hIrr t u v
    rw [show Combinatorics.Analytic.complexPgf (hittingLaw hM t u v) = hittingPgf hM t u v from
      (funext (hittingPgf_def hM t u v)).symm] at han
    simpa only [Complex.ofReal_one] using
      Combinatorics.Analytic.im_iteratedDeriv_eq_zero_of_real (c := 1) (by simpa using han)
        (Eventually.of_forall hreal) n
  exact Complex.ext (re_iteratedDeriv_hittingPgf_eq_integral_descFactorial hM hIrr n t u v) him

/-- Path-space form of `iteratedDeriv_hittingPgf_eq_integral_descFactorial`:
`iteratedDeriv n (hittingPgf hM t u v) 1` equals the complexified path-space expectation of
`((hittingTimeGeNat t v ω).descFactorial n : ℝ)`. -/
theorem iteratedDeriv_hittingPgf_eq_integral_descFactorial_hittingTimeGeNat {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (n t : ℕ) (u v : V) :
    iteratedDeriv n (hittingPgf hM t u v) 1 =
      Complex.ofReal (∫ ω : ℕ → V, ((hittingTimeGeNat t v ω).descFactorial n : ℝ)
        ∂(markovChainLaw (Measure.dirac u) (transitionKernel hM))) := by
  rw [iteratedDeriv_hittingPgf_eq_integral_descFactorial hM hIrr n t u v, hittingLaw_def,
    integral_map (measurable_hittingTimeGeNat t v).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]

end FactorialMoments

/-! ### 4. Repaired Leibniz identity and Corollary `\label{cor:1}` -/

section PolynomialDerivHelpers

private lemma hasDerivAt_aeval_polynomial (p : Polynomial ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Polynomial.aeval w p) (Polynomial.aeval z p.derivative) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun w : ℂ ↦ Polynomial.aeval w (p + q)) =
        (fun w : ℂ ↦ Polynomial.aeval w p) + fun w : ℂ ↦ Polynomial.aeval w q :=
      funext fun w ↦ map_add _ _ _
    rw [heq, Polynomial.derivative_add, map_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, map_mul, map_natCast,
      Complex.coe_algebraMap, mul_assoc]
    exact (hasDerivAt_pow n z).const_mul (a : ℂ)

private lemma hasDerivAt_eval_polynomial (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p.eval t) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun t : ℝ ↦ (p + q).eval t) =
        (fun t : ℝ ↦ p.eval t) + fun t : ℝ ↦ q.eval t :=
      funext fun t ↦ Polynomial.eval_add
    rw [heq, Polynomial.derivative_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc] using
      (hasDerivAt_pow n x).const_mul a

private lemma iteratedDeriv_aeval_polynomial (p : Polynomial ℝ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ Polynomial.aeval w p) z =
      Polynomial.aeval z (Polynomial.derivative^[n] p) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have hderiv : deriv (fun w : ℂ ↦ Polynomial.aeval w p) =
        fun w : ℂ ↦ Polynomial.aeval w p.derivative :=
      funext fun w ↦ (hasDerivAt_aeval_polynomial p w).deriv
    rw [iteratedDeriv_succ', hderiv, ih p.derivative, Function.iterate_succ_apply]

private lemma iteratedDeriv_eval_polynomial (p : Polynomial ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ p.eval t) x = (Polynomial.derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have hderiv : deriv (fun t : ℝ ↦ p.eval t) = fun t : ℝ ↦ p.derivative.eval t :=
      funext fun t ↦ (hasDerivAt_eval_polynomial p t).deriv
    rw [iteratedDeriv_succ', hderiv, ih p.derivative, Function.iterate_succ_apply]

private lemma aeval_ofReal_eq_eval (p : Polynomial ℝ) (x : ℝ) :
    Polynomial.aeval (x : ℂ) p = Complex.ofReal (p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private lemma iteratedDeriv_aeval_ofReal (p : Polynomial ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun w : ℂ ↦ Polynomial.aeval w p) (x : ℂ) =
      Complex.ofReal (iteratedDeriv n (fun t : ℝ ↦ p.eval t) x) := by
  rw [iteratedDeriv_aeval_polynomial, iteratedDeriv_eval_polynomial, aeval_ofReal_eq_eval]

private lemma iteratedDeriv_minorDetC_ofReal {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (v : V) (s : ℕ) (x : ℝ) :
    iteratedDeriv s (minorDetC M v) (x : ℂ) =
      Complex.ofReal (iteratedDeriv s (minorDet M v) x) := by
  have heqC : minorDetC M v = fun w : ℂ ↦ Polynomial.aeval w (minorDetPoly M v) :=
    funext fun w ↦ (minorDetPoly_aeval M v w).symm
  have heqR : minorDet M v = fun t : ℝ ↦ (minorDetPoly M v).eval t :=
    funext fun t ↦ (minorDetPoly_eval M v t).symm
  rw [heqC, heqR, iteratedDeriv_aeval_ofReal]

private lemma iteratedDeriv_minorDetC_eq_zero_of_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (v : V) {s : ℕ} (hs : Fintype.card V ≤ s) (z : ℂ) :
    iteratedDeriv s (minorDetC M v) z = 0 := by
  have : Nonempty V := ⟨v⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have heqC : minorDetC M v = fun w : ℂ ↦ Polynomial.aeval w (minorDetPoly M v) :=
    funext fun w ↦ (minorDetPoly_aeval M v w).symm
  have hlt : (minorDetPoly M v).natDegree < s :=
    lt_of_le_of_lt (natDegree_minorDetPoly_le M v) (by omega)
  rw [heqC, iteratedDeriv_aeval_polynomial, Polynomial.iterate_derivative_eq_zero hlt, map_zero]

private lemma iteratedDeriv_minorDet_eq_zero_of_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (v : V) {s : ℕ} (hs : Fintype.card V ≤ s) (x : ℝ) :
    iteratedDeriv s (minorDet M v) x = 0 := by
  rw [← Complex.ofReal_inj, ← iteratedDeriv_minorDetC_ofReal]
  exact iteratedDeriv_minorDetC_eq_zero_of_card_le M v hs (x : ℂ)

end PolynomialDerivHelpers

section LeibnizAndCorollaryOne

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Repaired Leibniz rule for `kemenySeries hM 1 u` at `1`: differentiates
`kemenySeries hM 1 u = ∑ v : V, hittingPgf hM 1 u v * minorDetC M v` `n` times at `1`. -/
theorem iteratedDeriv_kemenySeries_one_eq_leibniz {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (n : ℕ) (u : V) :
    iteratedDeriv n (kemenySeries hM 1 u) 1 =
      ∑ s ∈ Finset.range (n + 1), (n.choose s : ℂ) * ∑ v : V,
        iteratedDeriv s (hittingPgf hM 1 u v) 1 * iteratedDeriv (n - s) (minorDetC M v) 1 := by
  have : Nonempty V := ⟨u⟩
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    exact one_lt_hittingOpenRadius hM hIrr
  have hG_cd : ∀ v : V, ContDiffAt ℂ n (hittingPgf hM 1 u v) 1 := fun v ↦
    (analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr 1 u v 1 h1).contDiffAt.of_le le_top
  have hpi_cd : ∀ v : V, ContDiffAt ℂ n (minorDetC M v) 1 := fun v ↦
    (analyticOnNhd_minorDetC M v 1 (Set.mem_univ 1)).contDiffAt.of_le le_top
  rw [show kemenySeries hM 1 u = fun z ↦ ∑ v : V, hittingPgf hM 1 u v z * minorDetC M v z from
      funext (kemenySeries_def hM 1 u),
    iteratedDeriv_fun_sum fun v _ ↦ (hG_cd v).mul (hpi_cd v)]
  have hterm : ∀ v : V, iteratedDeriv n (fun z ↦ hittingPgf hM 1 u v z * minorDetC M v z) 1 =
      ∑ s ∈ Finset.range (n + 1), (n.choose s : ℂ) *
        (iteratedDeriv s (hittingPgf hM 1 u v) 1 * iteratedDeriv (n - s) (minorDetC M v) 1) :=
    fun v ↦ by
      rw [iteratedDeriv_fun_mul (hG_cd v) (hpi_cd v)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum]

/-- Complex factorial-normalized Leibniz identity: for all `n : ℕ` and `u : V`,
`iteratedDeriv n (kemenySeries hM 1 u) 1 / n!` splits as a finite sum over
`s ≤ min n (Fintype.card V - 1)` and `v : V`. -/
theorem iteratedDeriv_kemenySeries_one_div_factorial_eq {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (n : ℕ) (u : V) :
    iteratedDeriv n (kemenySeries hM 1 u) 1 / (n.factorial : ℂ) =
      ∑ s ∈ Finset.Iic (min n (Fintype.card V - 1)), ∑ v : V,
        (Complex.ofReal (∫ k : ℕ, (k.descFactorial (n - s) : ℝ) ∂(hittingLaw hM 1 u v)) /
          ((n - s).factorial : ℂ)) *
          (iteratedDeriv s (minorDetC M v) 1 / (s.factorial : ℂ)) := by
  have : Nonempty V := ⟨u⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [iteratedDeriv_kemenySeries_one_eq_leibniz hM hIrr n u, Finset.sum_div]
  have hterm : ∀ s ∈ Finset.range (n + 1),
      (n.choose s : ℂ) * (∑ v : V,
        iteratedDeriv s (hittingPgf hM 1 u v) 1 * iteratedDeriv (n - s) (minorDetC M v) 1) /
        (n.factorial : ℂ) =
      ∑ v : V, (iteratedDeriv s (hittingPgf hM 1 u v) 1 / (s.factorial : ℂ)) *
        (iteratedDeriv (n - s) (minorDetC M v) 1 / ((n - s).factorial : ℂ)) := fun s hs ↦ by
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hbinom := Nat.choose_mul_factorial_mul_factorial hsn
    have hs_ne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hns_ne : ((n - s).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - s))
    have hc_ne : (n.choose s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsn).ne'
    have hbinomC : (n.choose s : ℂ) * (s.factorial : ℂ) * ((n - s).factorial : ℂ) =
        (n.factorial : ℂ) := by exact_mod_cast hbinom
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← hbinomC]
    field_simp [hs_ne, hns_ne, hc_ne]
  rw [Finset.sum_congr rfl hterm]
  have href : (∑ s ∈ Finset.range (n + 1), ∑ v : V,
        (iteratedDeriv s (hittingPgf hM 1 u v) 1 / (s.factorial : ℂ)) *
          (iteratedDeriv (n - s) (minorDetC M v) 1 / ((n - s).factorial : ℂ))) =
      ∑ s ∈ Finset.range (n + 1), ∑ v : V,
        (Complex.ofReal (∫ k : ℕ, (k.descFactorial (n - s) : ℝ) ∂(hittingLaw hM 1 u v)) /
          ((n - s).factorial : ℂ)) *
          (iteratedDeriv s (minorDetC M v) 1 / (s.factorial : ℂ)) := by
    rw [← Finset.sum_range_reflect (fun s ↦ ∑ v : V,
      (iteratedDeriv s (hittingPgf hM 1 u v) 1 / (s.factorial : ℂ)) *
        (iteratedDeriv (n - s) (minorDetC M v) 1 / ((n - s).factorial : ℂ))) (n + 1)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hsn]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [iteratedDeriv_hittingPgf_eq_integral_descFactorial hM hIrr (n - s) 1 u v]
  rw [href]
  refine (Finset.sum_subset ?_ fun s hs hnot ↦ ?_).symm
  · intro s hs
    rw [Finset.mem_Iic] at hs
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hs.trans (min_le_left _ _)))
  · have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [Finset.mem_Iic, not_le, min_lt_iff] at hnot
    have hcard_le : Fintype.card V ≤ s := by omega
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [iteratedDeriv_minorDetC_eq_zero_of_card_le M v hcard_le 1, zero_div, mul_zero]

/-- Real polynomial form of `\label{eq:qgt}`: for all `n : ℕ` and `u : V`,
`iteratedDeriv n (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 / (n.factorial : ℝ)` equals the
factorial-weighted sum of descending factorial moments of `hittingLaw hM 1 u v` against derivatives
of `minorDet M v` at `1`. -/
theorem iteratedDeriv_id_mul_kemenyPoly_one_div_factorial_eq {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (n : ℕ) (u : V) :
    iteratedDeriv n (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 / (n.factorial : ℝ) =
      ∑ s ∈ Finset.Iic (min n (Fintype.card V - 1)), ∑ v : V,
        ((∫ k : ℕ, (k.descFactorial (n - s) : ℝ) ∂(hittingLaw hM 1 u v)) /
          ((n - s).factorial : ℝ)) *
          (iteratedDeriv s (minorDet M v) 1 / (s.factorial : ℝ)) := by
  have : Nonempty V := ⟨u⟩
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]
    exact one_lt_hittingOpenRadius hM hIrr
  have hev : kemenySeries hM 1 u =ᶠ[𝓝 (1 : ℂ)]
      fun z : ℂ ↦ Polynomial.aeval z (Polynomial.X * kemenyPoly M) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h1] with z hz
    rw [kemenySeries_eq_pow_mul_kemenyPoly_hittingOpenRadius hM hIrr 1 u hz, pow_one, map_mul,
      Polynomial.aeval_X]
  have hLHS : iteratedDeriv n (kemenySeries hM 1 u) 1 =
      Complex.ofReal (iteratedDeriv n (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1) := by
    rw [hev.iteratedDeriv_eq n, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, iteratedDeriv_aeval_ofReal]
    congr 2
    ext t
    simp
  have hC := iteratedDeriv_kemenySeries_one_div_factorial_eq hM hIrr n u
  rw [hLHS] at hC
  have hcast : Complex.ofReal (iteratedDeriv n (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 /
        (n.factorial : ℝ)) =
      Complex.ofReal (∑ s ∈ Finset.Iic (min n (Fintype.card V - 1)), ∑ v : V,
        ((∫ k : ℕ, (k.descFactorial (n - s) : ℝ) ∂(hittingLaw hM 1 u v)) /
          ((n - s).factorial : ℝ)) *
          (iteratedDeriv s (minorDet M v) 1 / (s.factorial : ℝ))) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, hC, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Complex.ofReal_one, iteratedDeriv_minorDetC_ofReal]
    simp
  exact Complex.ofReal_inj.mp hcast

/-- Specialization of `iteratedDeriv_id_mul_kemenyPoly_one_div_factorial_eq` at `n = 1`:
`deriv (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 = kemenyWeightedSum hM 1 u +
∑ v : V, deriv (minorDet M v) 1`. -/
theorem deriv_id_mul_kemenyPoly_one_eq {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u : V) :
    deriv (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 =
      kemenyWeightedSum hM 1 u + ∑ v : V, deriv (minorDet M v) 1 := by
  have : Nonempty V := ⟨u⟩
  have h1 := iteratedDeriv_id_mul_kemenyPoly_one_div_factorial_eq hM hIrr 1 u
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
  have hsum_ext : ∑ s ∈ Finset.Iic (min 1 (Fintype.card V - 1)), ∑ v : V,
        ((∫ k : ℕ, (k.descFactorial (1 - s) : ℝ) ∂(hittingLaw hM 1 u v)) /
          ((1 - s).factorial : ℝ)) *
          (iteratedDeriv s (minorDet M v) 1 / (s.factorial : ℝ)) =
      ∑ s ∈ Finset.Iic 1, ∑ v : V,
        ((∫ k : ℕ, (k.descFactorial (1 - s) : ℝ) ∂(hittingLaw hM 1 u v)) /
          ((1 - s).factorial : ℝ)) *
          (iteratedDeriv s (minorDet M v) 1 / (s.factorial : ℝ)) := by
    refine Finset.sum_subset ?_ fun s hs hnot ↦ ?_
    · intro s hs; rw [Finset.mem_Iic] at hs ⊢; exact hs.trans (min_le_left _ _)
    · rw [Finset.mem_Iic] at hs
      rw [Finset.mem_Iic, not_le, min_lt_iff] at hnot
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [iteratedDeriv_minorDet_eq_zero_of_card_le M v (by omega : Fintype.card V ≤ s) 1,
        zero_div, mul_zero]
  rw [h1, hsum_ext, show Finset.Iic 1 = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  congr 1
  · rw [kemenyWeightedSum_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Nat.sub_zero, Nat.descFactorial_one, Nat.factorial_one, Nat.cast_one, div_one,
      iteratedDeriv_zero, Nat.factorial_zero, stationaryDetMeasure_def, meanHittingTimeReal_def]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, integral_const, probReal_univ,
      smul_eq_mul, mul_one, Nat.factorial_zero, div_one, one_mul, iteratedDeriv_one,
      Nat.factorial_one]

/-- Kemeny's constancy theorem deduced from `deriv_id_mul_kemenyPoly_one_eq`:
`kemenyWeightedSum hM 1 u = kemenyWeightedSum hM 1 w` for all `u w : V`. -/
theorem kemenyWeightedSum_one_eq_const_of_cor1 {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u w : V) :
    kemenyWeightedSum hM 1 u = kemenyWeightedSum hM 1 w := by
  have hu := deriv_id_mul_kemenyPoly_one_eq hM hIrr u
  have hw := deriv_id_mul_kemenyPoly_one_eq hM hIrr w
  linarith

end LeibnizAndCorollaryOne

/-! ### 5. Higher-degree factorial moment identity (`n ≥ Fintype.card V + 1`) -/

section DescFactorialProdHelpers

private noncomputable def descFactorialProdFun {V : Type*} (n t : ℕ) (p : (ℕ → V) × V) : ℝ :=
  ((hittingTimeGeNat t p.2 p.1).descFactorial n : ℝ)

private lemma descFactorialProdFun_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (n t : ℕ)
    (p : (ℕ → V) × V) :
    descFactorialProdFun n t p =
      ∑ v : V, ((hittingTimeGeNat t v p.1).descFactorial n : ℝ) *
        (if p.2 = v then (1 : ℝ) else 0) := by
  rw [descFactorialProdFun, Finset.sum_eq_single p.2]
  · simp
  · intro v _ hv; simp [hv.symm]
  · intro hmem; exact absurd (Finset.mem_univ p.2) hmem

private lemma descFactorial_hittingAfter_eq_comp {V Ω : Type*} (C : ℕ → Ω → V) (X : Ω → V)
    (n t : ℕ) :
    (fun ω ↦ ((((hittingAfter C {X ω} t ω).untopD 0).descFactorial n : ℕ) : ℝ)) =
      descFactorialProdFun n t ∘ fun ω ↦ ((fun k ↦ C k ω), X ω) := rfl

private lemma measurable_descFactorialProdFun {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (n t : ℕ) :
    Measurable (descFactorialProdFun (V := V) n t) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [show descFactorialProdFun (V := V) n t = fun p : (ℕ → V) × V ↦
      ∑ v : V, ((hittingTimeGeNat t v p.1).descFactorial n : ℝ) *
        (if p.2 = v then (1 : ℝ) else 0) from
    funext (descFactorialProdFun_eq_sum n t)]
  refine Finset.measurable_sum Finset.univ fun v _ ↦ ?_
  exact ((measurable_of_countable (fun k : ℕ ↦ (k.descFactorial n : ℝ))).comp
      ((measurable_hittingTimeGeNat t v).comp measurable_fst)).mul
    (Measurable.ite ((measurableSet_singleton v).preimage measurable_snd)
      measurable_const measurable_const)

end DescFactorialProdHelpers

section HigherDegreeMoments

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma integrable_descFactorial_term_prod {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (n t : ℕ) (u v : V) :
    Integrable (fun p : (ℕ → V) × V ↦ ((hittingTimeGeNat t v p.1).descFactorial n : ℝ) *
        (if p.2 = v then (1 : ℝ) else 0))
      ((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
        (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure) := by
  have h_hit := integrable_descFactorial_hittingTimeGeNat hM hIrr n t u v
  have h_ind : Integrable (fun x : V ↦ if x = v then (1 : ℝ) else 0)
      (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure :=
    Integrable.of_bound (Measurable.ite (measurableSet_singleton v)
      measurable_const measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        split_ifs <;> norm_num)
  exact h_hit.mul_prod h_ind

private lemma integrable_descFactorialProdFun {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (n t : ℕ) (u : V) :
    Integrable (descFactorialProdFun n t)
      ((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
        (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure) := by
  rw [show descFactorialProdFun (V := V) n t = fun p : (ℕ → V) × V ↦
      ∑ v : V, ((hittingTimeGeNat t v p.1).descFactorial n : ℝ) *
        (if p.2 = v then (1 : ℝ) else 0) from
    funext (descFactorialProdFun_eq_sum n t)]
  exact integrable_finsetSum Finset.univ fun v _ ↦
    integrable_descFactorial_term_prod hM hIrr n t u v

private lemma integral_descFactorialProdFun_eq {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (n t : ℕ) (u : V) :
    ∫ p : (ℕ → V) × V, descFactorialProdFun n t p
        ∂((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
          (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure) =
      ∑ v : V, stationaryDetProb M v *
        ∫ k : ℕ, (k.descFactorial n : ℝ) ∂(hittingLaw hM t u v) := by
  rw [show descFactorialProdFun (V := V) n t = fun p : (ℕ → V) × V ↦
      ∑ v : V, ((hittingTimeGeNat t v p.1).descFactorial n : ℝ) *
        (if p.2 = v then (1 : ℝ) else 0) from
    funext (descFactorialProdFun_eq_sum n t),
    integral_finsetSum Finset.univ fun v _ ↦ integrable_descFactorial_term_prod hM hIrr n t u v]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_prod_mul (f := fun w : ℕ → V ↦ ((hittingTimeGeNat t v w).descFactorial n : ℝ))
    (g := fun x : V ↦ if x = v then (1 : ℝ) else 0), mul_comm]
  congr 1
  · have hind_eq : (fun x : V ↦ if x = v then (1 : ℝ) else 0) = ({v} : Set V).indicator 1 := by
      ext x; simp [Set.indicator_apply]
    rw [hind_eq, integral_indicator_one (measurableSet_singleton v), measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v)]
    exact (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toReal_toPMF_apply v
  · rw [hittingLaw_def, integral_map (measurable_hittingTimeGeNat t v).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]

/-- Integrability of the `n`-th descending factorial of `((hittingAfter C {X ω} t ω).untopD 0)`
for any realization `C` of the Markov chain started at `u` and an independent stationary target
`X`. -/
theorem integrable_descFactorial_hittingAfter_indep_stationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (n t : ℕ) (u : V) {C : ℕ → Ω → V} {X : Ω → V}
    (hC : HasLaw (fun ω k ↦ C k ω)
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)) P)
    (hX : HasLaw X (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure P)
    (hInd : IndepFun (fun ω k ↦ C k ω) X P) :
    Integrable (fun ω ↦ ((((hittingAfter C {X ω} t ω).untopD 0).descFactorial n : ℕ) : ℝ)) P := by
  rw [descFactorial_hittingAfter_eq_comp C X n t]
  exact ((indepFun_iff_hasLaw_prodMk_prod hC hX).mp hInd).integrable_comp
    (integrable_descFactorialProdFun hM hIrr n t u)

/-- General random-variable factorial moment formula: for any realization `C` of the Markov chain
started at `u` and an independent stationary target `X`, the expectation of
`((hittingAfter C {X ω} t ω).untopD 0).descFactorial n` equals the `stationaryDetProb`-weighted
average of the `n`-th descending factorial moments under `hittingLaw hM t u v`. -/
theorem integral_descFactorial_hittingAfter_indep_stationary_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (n t : ℕ) (u : V) {C : ℕ → Ω → V} {X : Ω → V}
    (hC : HasLaw (fun ω k ↦ C k ω)
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)) P)
    (hX : HasLaw X (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure P)
    (hInd : IndepFun (fun ω k ↦ C k ω) X P) :
    ∫ ω, ((((hittingAfter C {X ω} t ω).untopD 0).descFactorial n : ℕ) : ℝ) ∂P =
      ∑ v : V, stationaryDetProb M v *
        ∫ k : ℕ, (k.descFactorial n : ℝ) ∂(hittingLaw hM t u v) := by
  rw [descFactorial_hittingAfter_eq_comp C X n t,
    ((indepFun_iff_hasLaw_prodMk_prod hC hX).mp hInd).integral_comp
      (measurable_descFactorialProdFun n t).aestronglyMeasurable]
  exact integral_descFactorialProdFun_eq hM hIrr n t u

/-- Higher-degree factorial moment identity (`Fintype.card V + 1 ≤ n`): for each starting state
`u : V`, the `s = 0` factorial moment sum equals the negated tail sum over `1 ≤ s ≤ |V| - 1`. -/
theorem sum_descFactorial_hittingLaw_eq_neg_sum {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) {n : ℕ} (hn : Fintype.card V + 1 ≤ n) (u : V) :
    ∑ v : V,
        ((∫ k : ℕ, (k.descFactorial n : ℝ) ∂(hittingLaw hM 1 u v)) / (n.factorial : ℝ)) *
          stationaryDetMeasure M v =
      -∑ s ∈ Finset.Icc 1 (Fintype.card V - 1), ∑ v : V,
        ((∫ k : ℕ, (k.descFactorial (n - s) : ℝ) ∂(hittingLaw hM 1 u v)) /
          ((n - s).factorial : ℝ)) *
          (iteratedDeriv s (minorDet M v) 1 / (s.factorial : ℝ)) := by
  have : Nonempty V := ⟨u⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hdeg : (Polynomial.X * kemenyPoly M).natDegree < n := by
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    have hX := Polynomial.natDegree_X_le (R := ℝ)
    have hK := natDegree_kemenyPoly_le hM
    omega
  have hzero : iteratedDeriv n (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 = 0 := by
    have heq : (fun t : ℝ ↦ t * (kemenyPoly M).eval t) =
        fun t : ℝ ↦ (Polynomial.X * kemenyPoly M).eval t := by
      ext t; simp
    rw [heq, iteratedDeriv_eval_polynomial, Polynomial.iterate_derivative_eq_zero hdeg,
      Polynomial.eval_zero]
  have hqgt := iteratedDeriv_id_mul_kemenyPoly_one_div_factorial_eq hM hIrr n u
  rw [hzero, zero_div] at hqgt
  have hmin : min n (Fintype.card V - 1) = Fintype.card V - 1 := Nat.min_eq_right (by omega)
  have hIic : Finset.Iic (Fintype.card V - 1) = insert 0 (Finset.Icc 1 (Fintype.card V - 1)) := by
    ext s; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hmin, hIic, Finset.sum_insert (by simp)] at hqgt
  simp only [Nat.sub_zero, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    ← stationaryDetMeasure_def] at hqgt
  exact eq_neg_iff_add_eq_zero.mpr hqgt.symm

/-- Stationary-probability form of `sum_descFactorial_hittingLaw_eq_neg_sum`: expresses the `s = 0`
term as `detPartitionSum M * ∑ v : V, stationaryDetProb M v * ...`. -/
theorem detPartitionSum_mul_sum_stationaryDetProb_descFactorial_eq_neg_sum {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) {n : ℕ}
    (hn : Fintype.card V + 1 ≤ n) (u : V) :
    detPartitionSum M * ∑ v : V, stationaryDetProb M v *
        ((∫ k : ℕ, (k.descFactorial n : ℝ) ∂(hittingLaw hM 1 u v)) / (n.factorial : ℝ)) =
      -∑ s ∈ Finset.Icc 1 (Fintype.card V - 1), ∑ v : V,
        ((∫ k : ℕ, (k.descFactorial (n - s) : ℝ) ∂(hittingLaw hM 1 u v)) /
          ((n - s).factorial : ℝ)) *
          (iteratedDeriv s (minorDet M v) 1 / (s.factorial : ℝ)) := by
  have : Nonempty V := ⟨u⟩
  have hZ : detPartitionSum M ≠ 0 := (detPartitionSum_pos hM hIrr).ne'
  rw [← sum_descFactorial_hittingLaw_eq_neg_sum hM hIrr hn u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [stationaryDetProb_def]
  field_simp [hZ]

/-- General `(HasLaw, IndepFun)` expectation form of `sum_descFactorial_hittingLaw_eq_neg_sum` for
`Fintype.card V + 1 ≤ n`. -/
theorem detPartitionSum_mul_integral_descFactorial_eq_neg_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) {n : ℕ} (hn : Fintype.card V + 1 ≤ n) (u : V)
    {C : ℕ → Ω → V} {X : Ω → V}
    (hC : HasLaw (fun ω k ↦ C k ω)
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)) P)
    (hX : HasLaw X (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure P)
    (hInd : IndepFun (fun ω k ↦ C k ω) X P) :
    detPartitionSum M *
        ∫ ω, ((((hittingAfter C {X ω} 1 ω).untopD 0).descFactorial n : ℕ) : ℝ) /
          (n.factorial : ℝ) ∂P =
      -∑ s ∈ Finset.Icc 1 (Fintype.card V - 1), ∑ v : V,
        ((∫ k : ℕ, (k.descFactorial (n - s) : ℝ) ∂(hittingLaw hM 1 u v)) /
          ((n - s).factorial : ℝ)) *
          (iteratedDeriv s (minorDet M v) 1 / (s.factorial : ℝ)) := by
  rw [integral_div,
    integral_descFactorial_hittingAfter_indep_stationary_eq hM hIrr n 1 u hC hX hInd,
    Finset.sum_div,
    ← detPartitionSum_mul_sum_stationaryDetProb_descFactorial_eq_neg_sum hM hIrr hn u]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mul_div_assoc]

end HigherDegreeMoments

/-! ### 6. Variance Remark -/

section VarianceIdentity

private lemma natCast_sq_eq_descFactorial_two_add (k : ℕ) :
    (k : ℝ) ^ 2 = (k.descFactorial 2 : ℝ) + (k : ℝ) := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Variance $\mathsf{Var}_u(\tau_X^{\ge 1})$ of the first positive hitting time of an
independent stationary target $X \sim \rho$, defined on the canonical product space
`(ℕ → V) × V`. -/
noncomputable def stationaryHittingVar {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u : V) : ℝ :=
  ProbabilityTheory.variance (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat 1 p.2 p.1 : ℝ))
    ((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
      (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure)

/-- Unfolding formula for `stationaryHittingVar`. -/
theorem stationaryHittingVar_def {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u : V) :
    stationaryHittingVar hM hIrr u =
      ProbabilityTheory.variance (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat 1 p.2 p.1 : ℝ))
        ((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
          (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure) := rfl

/-- The stationary-target hitting time `p ↦ (hittingTimeGeNat t p.2 p.1 : ℝ)` belongs to $L^2$ on
the canonical product space `(ℕ → V) × V`. -/
theorem memLp_two_hittingTimeGeNat_prod_stationary {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (t : ℕ) (u : V) :
    MemLp (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat t p.2 p.1 : ℝ)) 2
      ((markovChainLaw (Measure.dirac u) (transitionKernel hM)).prod
        (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure) := by
  have hmeas : Measurable (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat t p.2 p.1 : ℝ)) := by
    have heq_f : (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat t p.2 p.1 : ℝ)) =
        descFactorialProdFun 1 t := by
      ext p; simp [descFactorialProdFun]
    rw [heq_f]
    exact measurable_descFactorialProdFun 1 t
  refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr ?_
  have heq : (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat t p.2 p.1 : ℝ) ^ 2) =
      fun p ↦ descFactorialProdFun 2 t p + descFactorialProdFun 1 t p := by
    ext p
    simpa [descFactorialProdFun] using
      natCast_sq_eq_descFactorial_two_add (hittingTimeGeNat t p.2 p.1)
  rw [heq]
  exact (integrable_descFactorialProdFun hM hIrr 2 t u).add
    (integrable_descFactorialProdFun hM hIrr 1 t u)

/-- Expresses `stationaryHittingVar hM hIrr u` in terms of the second descending factorial moment
and `stationaryHittingMean hM 1 u`. -/
theorem stationaryHittingVar_eq_descFactorial {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u : V) :
    stationaryHittingVar hM hIrr u =
      (∑ v : V, stationaryDetProb M v *
          ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(hittingLaw hM 1 u v)) +
        stationaryHittingMean hM 1 u - stationaryHittingMean hM 1 u ^ 2 := by
  have : Nonempty V := ⟨u⟩
  let μC := markovChainLaw (Measure.dirac u) (transitionKernel hM)
  let ρ := (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure
  have hL2 := memLp_two_hittingTimeGeNat_prod_stationary hM hIrr 1 u
  rw [stationaryHittingVar_def, variance_eq_sub hL2]
  have hmean : ∫ p : (ℕ → V) × V, (hittingTimeGeNat 1 p.2 p.1 : ℝ) ∂(μC.prod ρ) =
      stationaryHittingMean hM 1 u :=
    integral_hittingTimeGeNat_prod_stationary_eq hM hIrr 1 u
  have hsq : (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat 1 p.2 p.1 : ℝ) ^ 2) =
      fun p ↦ descFactorialProdFun 2 1 p + descFactorialProdFun 1 1 p := by
    ext p
    simpa [descFactorialProdFun] using
      natCast_sq_eq_descFactorial_two_add (hittingTimeGeNat 1 p.2 p.1)
  have h2 : ∫ p : (ℕ → V) × V, ((hittingTimeGeNat 1 p.2 p.1 : ℝ) ^ 2) ∂(μC.prod ρ) =
      (∑ v : V, stationaryDetProb M v *
          ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(hittingLaw hM 1 u v)) +
        stationaryHittingMean hM 1 u := by
    rw [hsq, integral_add (integrable_descFactorialProdFun hM hIrr 2 1 u)
        (integrable_descFactorialProdFun hM hIrr 1 1 u),
      integral_descFactorialProdFun_eq hM hIrr 2 1 u,
      integral_descFactorialProdFun_eq hM hIrr 1 1 u, stationaryHittingMean_def]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mul_comm, meanHittingTimeReal_def]
    simp
  change ∫ p, (hittingTimeGeNat 1 p.2 p.1 : ℝ) ^ 2 ∂(μC.prod ρ) -
      (∫ p, (hittingTimeGeNat 1 p.2 p.1 : ℝ) ∂(μC.prod ρ)) ^ 2 = _
  rw [h2, hmean]

/-- General random-variable variance formula: for any realization `C` of the Markov chain started
at `u` and an independent stationary target `X` on `(Ω, P)`, the variance of
`((hittingAfter C {X ω} 1 ω).untopD 0 : ℝ)` equals `stationaryHittingVar hM hIrr u`. -/
theorem variance_hittingAfter_indep_stationary_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (u : V) {C : ℕ → Ω → V} {X : Ω → V}
    (hC : HasLaw (fun ω k ↦ C k ω)
      (markovChainLaw (Measure.dirac u) (transitionKernel hM)) P)
    (hX : HasLaw X (@isProbDist_stationaryDetProb V _ _ ⟨u⟩ M hM hIrr).toPMF.toMeasure P)
    (hInd : IndepFun (fun ω k ↦ C k ω) X P) :
    ProbabilityTheory.variance (fun ω ↦ (((hittingAfter C {X ω} 1 ω).untopD 0 : ℕ) : ℝ)) P =
      stationaryHittingVar hM hIrr u := by
  have hpair := (indepFun_iff_hasLaw_prodMk_prod hC hX).mp hInd
  have hcomp : (fun ω ↦ (((hittingAfter C {X ω} 1 ω).untopD 0 : ℕ) : ℝ)) =
      (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat 1 p.2 p.1 : ℝ)) ∘
        fun ω ↦ ((fun k ↦ C k ω), X ω) := rfl
  have hmeas : Measurable (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat 1 p.2 p.1 : ℝ)) := by
    have heq_f : (fun p : (ℕ → V) × V ↦ (hittingTimeGeNat 1 p.2 p.1 : ℝ)) =
        descFactorialProdFun 1 1 := by
      ext p; simp [descFactorialProdFun]
    rw [heq_f]
    exact measurable_descFactorialProdFun 1 1
  rw [hcomp, ← variance_map hmeas.aemeasurable hpair.aemeasurable, hpair.map_eq,
    stationaryHittingVar_def]

/-- Second-derivative identity: for `3 ≤ Fintype.card V` and every `u : V`,
`iteratedDeriv 2 (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 / 2` expands into the second falling
factorial moment term, the first-derivative minor term, and the second-derivative minor term. -/
theorem iteratedDeriv_two_id_mul_kemenyPoly_one_eq {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (hcard : 3 ≤ Fintype.card V) (u : V) :
    iteratedDeriv 2 (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 / 2 =
      (detPartitionSum M / 2) * ∑ v : V, stationaryDetProb M v *
          ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(hittingLaw hM 1 u v) +
        ∑ v : V, meanHittingTimeReal hM 1 u v * deriv (minorDet M v) 1 +
        ∑ v : V, iteratedDeriv 2 (minorDet M v) 1 / 2 := by
  have : Nonempty V := ⟨u⟩
  have hZ : detPartitionSum M ≠ 0 := (detPartitionSum_pos hM hIrr).ne'
  have h2 := iteratedDeriv_id_mul_kemenyPoly_one_div_factorial_eq hM hIrr 2 u
  have hmin : min 2 (Fintype.card V - 1) = 2 := Nat.min_eq_left (by omega)
  rw [hmin, show Finset.Iic 2 = {0, 1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h2
  simp only [Nat.factorial_two, Nat.cast_ofNat] at h2
  rw [h2, ← add_assoc]
  congr 1
  · congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [Nat.sub_zero, Nat.factorial_two, Nat.cast_ofNat, iteratedDeriv_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, stationaryDetProb_def,
        stationaryDetMeasure_def]
      field_simp [hZ]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [Nat.reduceSub, Nat.descFactorial_one, Nat.factorial_one, Nat.cast_one, div_one,
        iteratedDeriv_one, ← meanHittingTimeReal_def]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, integral_const, probReal_univ,
      smul_eq_mul, mul_one, Nat.factorial_zero, div_one, one_mul]

private lemma exists_const_stationaryHittingVar_add_of_nonempty [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) :
    ∃ C : ℝ, ∀ u : V,
      (detPartitionSum M / 2) * stationaryHittingVar hM hIrr u +
        ∑ v : V, meanHittingTimeReal hM 1 u v * deriv (minorDet M v) 1 = C := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  let d2 := iteratedDeriv 2 (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 / 2
  let m0 := stationaryHittingMean hM 1 u₀
  let p2 := ∑ v : V, iteratedDeriv 2 (minorDet M v) 1 / 2
  refine ⟨d2 + (detPartitionSum M / 2) * (m0 - m0 ^ 2) - p2, fun u ↦ ?_⟩
  have hZ : detPartitionSum M ≠ 0 := (detPartitionSum_pos hM hIrr).ne'
  have hq := iteratedDeriv_id_mul_kemenyPoly_one_div_factorial_eq hM hIrr 2 u
  have hsum_ext : ∑ s ∈ Finset.Iic (min 2 (Fintype.card V - 1)), ∑ v : V,
        ((∫ k : ℕ, (k.descFactorial (2 - s) : ℝ) ∂(hittingLaw hM 1 u v)) /
          ((2 - s).factorial : ℝ)) *
          (iteratedDeriv s (minorDet M v) 1 / (s.factorial : ℝ)) =
      ∑ s ∈ Finset.Iic 2, ∑ v : V,
        ((∫ k : ℕ, (k.descFactorial (2 - s) : ℝ) ∂(hittingLaw hM 1 u v)) /
          ((2 - s).factorial : ℝ)) *
          (iteratedDeriv s (minorDet M v) 1 / (s.factorial : ℝ)) := by
    refine Finset.sum_subset ?_ fun s hs hnot ↦ ?_
    · intro s hs; rw [Finset.mem_Iic] at hs ⊢; exact hs.trans (min_le_left _ _)
    · rw [Finset.mem_Iic] at hs
      rw [Finset.mem_Iic, not_le, min_lt_iff] at hnot
      have hcard_le : Fintype.card V ≤ s := by
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        omega
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [iteratedDeriv_minorDet_eq_zero_of_card_le M v hcard_le 1, zero_div, mul_zero]
  rw [hsum_ext, show Finset.Iic 2 = {0, 1, 2} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hq
  simp only [Nat.factorial_two, Nat.cast_ofNat] at hq
  have hd2_eq : d2 =
      (detPartitionSum M / 2) * ∑ v : V, stationaryDetProb M v *
          ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(hittingLaw hM 1 u v) +
        ∑ v : V, meanHittingTimeReal hM 1 u v * deriv (minorDet M v) 1 + p2 := by
    change iteratedDeriv 2 (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 / 2 =
      (detPartitionSum M / 2) * ∑ v : V, stationaryDetProb M v *
          ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(hittingLaw hM 1 u v) +
        ∑ v : V, meanHittingTimeReal hM 1 u v * deriv (minorDet M v) 1 +
        ∑ v : V, iteratedDeriv 2 (minorDet M v) 1 / 2
    rw [hq, ← add_assoc]
    congr 1
    · congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Nat.sub_zero, Nat.factorial_two, Nat.cast_ofNat, iteratedDeriv_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, stationaryDetProb_def,
          stationaryDetMeasure_def]
        field_simp [hZ]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [Nat.reduceSub, Nat.descFactorial_one, Nat.factorial_one, Nat.cast_one, div_one,
          iteratedDeriv_one, ← meanHittingTimeReal_def]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, integral_const, probReal_univ,
        smul_eq_mul, mul_one, Nat.factorial_zero, div_one, one_mul]
  have hm_eq : stationaryHittingMean hM 1 u = m0 := stationaryHittingMean_one_eq_const hM hIrr u u₀
  have hvar := stationaryHittingVar_eq_descFactorial hM hIrr u
  rw [hm_eq] at hvar
  linear_combination (detPartitionSum M / 2) * hvar - hd2_eq

/-- For `3 ≤ Fintype.card V`, there exists a constant `C : ℝ` (depending only on `M`) such that
`(detPartitionSum M / 2) * stationaryHittingVar hM hIrr u + ∑ v : V, meanHittingTimeReal hM 1 u v *
deriv (minorDet M v) 1 = C` for all `u : V`. -/
theorem exists_const_stationaryHittingVar_add {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) (hcard : 3 ≤ Fintype.card V) :
    ∃ C : ℝ, ∀ u : V,
      (detPartitionSum M / 2) * stationaryHittingVar hM hIrr u +
        ∑ v : V, meanHittingTimeReal hM 1 u v * deriv (minorDet M v) 1 = C := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u₀⟩ := hne
  let d2 := iteratedDeriv 2 (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 / 2
  let m0 := stationaryHittingMean hM 1 u₀
  let p2 := ∑ v : V, iteratedDeriv 2 (minorDet M v) 1 / 2
  refine ⟨d2 + (detPartitionSum M / 2) * (m0 - m0 ^ 2) - p2, fun u ↦ ?_⟩
  have hefd := iteratedDeriv_two_id_mul_kemenyPoly_one_eq hM hIrr hcard u
  have hm_eq : stationaryHittingMean hM 1 u = m0 := stationaryHittingMean_one_eq_const hM hIrr u u₀
  have hvar := stationaryHittingVar_eq_descFactorial hM hIrr u
  rw [hm_eq] at hvar
  dsimp [d2, p2]
  linear_combination (detPartitionSum M / 2) * hvar - hefd

/-- Variance spread identity: the difference between the maximum and minimum over `u : V` of
`stationaryHittingVar hM hIrr u` equals `2 / detPartitionSum M` times the difference between the
maximum and minimum of `∑ v : V, meanHittingTimeReal hM 1 u v * deriv (minorDet M v) 1`. -/
theorem sup_stationaryHittingVar_sub_inf_eq {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] :
    Finset.univ.sup' Finset.univ_nonempty (stationaryHittingVar hM hIrr) -
        Finset.univ.inf' Finset.univ_nonempty (stationaryHittingVar hM hIrr) =
      (2 / detPartitionSum M) *
        (Finset.univ.sup' Finset.univ_nonempty
            (fun u : V ↦ ∑ v : V, meanHittingTimeReal hM 1 u v * deriv (minorDet M v) 1) -
          Finset.univ.inf' Finset.univ_nonempty
            (fun u : V ↦ ∑ v : V, meanHittingTimeReal hM 1 u v * deriv (minorDet M v) 1)) := by
  obtain ⟨C, hC⟩ := exists_const_stationaryHittingVar_add_of_nonempty hM hIrr
  have hZ : 0 < detPartitionSum M := detPartitionSum_pos hM hIrr
  have hZ2 : 0 < 2 / detPartitionSum M := div_pos two_pos hZ
  let f : V → ℝ := stationaryHittingVar hM hIrr
  let g : V → ℝ := fun u : V ↦ ∑ v : V, meanHittingTimeReal hM 1 u v * deriv (minorDet M v) 1
  have hfg : ∀ u : V, f u = (2 / detPartitionSum M) * (C - g u) := fun u ↦ by
    have hu := hC u
    dsimp [f, g]
    field_simp [hZ.ne']
    linarith
  obtain ⟨u_max, _, hu_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  obtain ⟨u_min, _, hu_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  obtain ⟨v_max, _, hv_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  obtain ⟨v_min, _, hv_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have hsup_f : Finset.univ.sup' Finset.univ_nonempty f =
      (2 / detPartitionSum M) * (C - Finset.univ.inf' Finset.univ_nonempty g) := by
    apply le_antisymm
    · rw [hu_max, hfg u_max, hv_min]
      have hle : g v_min ≤ g u_max := by
        rw [← hv_min]; exact Finset.inf'_le g (Finset.mem_univ u_max)
      exact mul_le_mul_of_nonneg_left (by linarith) hZ2.le
    · rw [hv_min, ← hfg v_min]
      exact Finset.le_sup' f (Finset.mem_univ v_min)
  have hinf_f : Finset.univ.inf' Finset.univ_nonempty f =
      (2 / detPartitionSum M) * (C - Finset.univ.sup' Finset.univ_nonempty g) := by
    apply le_antisymm
    · rw [hv_max, ← hfg v_max]
      exact Finset.inf'_le f (Finset.mem_univ v_max)
    · rw [hu_min, hfg u_min, hv_max]
      have hle : g u_min ≤ g v_max := by
        rw [← hv_max]; exact Finset.le_sup' g (Finset.mem_univ u_min)
      exact mul_le_mul_of_nonneg_left (by linarith) hZ2.le
  change Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty f =
    (2 / detPartitionSum M) *
      (Finset.univ.sup' Finset.univ_nonempty g - Finset.univ.inf' Finset.univ_nonempty g)
  rw [hsup_f, hinf_f]
  ring

end VarianceIdentity

end Papers.arxiv_2510_26207
