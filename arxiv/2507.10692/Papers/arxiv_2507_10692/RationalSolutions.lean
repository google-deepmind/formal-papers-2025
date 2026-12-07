module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwar Al Ghabra, Benjamin Piché, Vasilisa
   Shramchenko, "Triangular isomonodromic solutions to a Fuchsian system from superelliptic
   curves", arXiv:2507.10692 (v3), https://arxiv.org/abs/2507.10692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.RiemannSurfaceIntegral
public import PaperLib.Analysis.Complex.SuperellipticCurve
public import PaperLib.Analysis.Complex.SuperellipticResidue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2507_10692.PartitionMatrix
public import Papers.arxiv_2507_10692.PolynomialSolutions
public import Papers.arxiv_2507_10692.Schlesinger

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Rational Schlesinger and Fuchsian Solutions for Negative `n` (`arXiv:2507.10692v3`)

Formalization of Section 5.2 (`\label{sect_rat2}`) of Anwar Al Ghabra, Benjamin Piché, and
Vasilisa Shramchenko, *Triangular isomonodromic solutions to a Fuchsian system from superelliptic
curves*, `arXiv:2507.10692v3`, under standard Lean axioms.

## Source correspondence

* Section 5.2 (`\label{sect_rat2}`), Eqs. `\label{poleak}`, `\label{contour}`,
  `\label{ratSchlesinger}`, `\label{rationsol2}`: `residue_omegaDiff_finiteBranchPt_of_not_dvd`,
  `residue_omegaDiff_finiteBranchPt_ne`, `residue_omegaDiff_finiteBranchPt_eq`,
  `sum_finiteResidue_eq_zero`, `sum_residue_omegaDiff_finiteBranchPt_eq_zero`,
  `ratSchlesingerMatrix`, `ratSchlesingerMatrix_eq_schlesingerMatrix`,
  `ratSchlesingerMatrix_offDiag_eq_zero_of_const`, `isSchlesingerSolution_ratSchlesingerMatrix`.
* Section 5.2, Corollary 12 (`\label{cor_rat2}`), Eq. `\label{Sj}`: `ratS`,
  `ratS_eq_contourIntegral`, `isFundamentalFuchsianSolution_ratS`.
* Section 5.2, Example 13: `example13_ratS_one`, `example13_ratS_two`,
  `example13_fuchsianCoeff`, `example13_fundamentalSolution`.
-/

public section

namespace Papers.arxiv_2507_10692

open Complex Filter IsManifold MeasureTheory Metric RiemannSurface Set Topology
open TauCeti.RiemannSurface (OneForm)
open scoped BigOperators Interval Manifold

/-- Under `Nat.Coprime n.natAbs m`, divisibility of `j * n.natAbs` by `m` is equivalent to
divisibility of `j` by `m`. -/
theorem dvd_mul_natAbs_iff {m j : ℕ} {n : ℤ} (hcop : Nat.Coprime n.natAbs m) :
    m ∣ j * n.natAbs ↔ m ∣ j :=
  hcop.symm.dvd_mul_right

private lemma omegaDiff_eq_superellipticForm {m N : ℕ} {a : Fin N → ℂ} (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (j : ℕ) (n : ℤ) (i : Fin N) :
    omegaDiff hm hN ha j n i = superellipticForm hm hN ha ((j : ℤ) * n) (a i) := by
  rw [omegaDiff_def, superellipticForm_def]

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma neg_mul_natAbs_eq {n : ℤ} (hn : n < 0) (j : ℕ) :
    (j : ℤ) * n = -((j * n.natAbs : ℕ) : ℤ) := by
  have h : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn.le
  rw [Nat.cast_mul, h]; ring

private lemma neg_mul_natAbs_eq_mul {m j : ℕ} {n : ℤ} (hn : n < 0) (hdvd : m ∣ j) :
    (j : ℤ) * n = -(((j * n.natAbs / m * m : ℕ)) : ℤ) := by
  rw [neg_mul_natAbs_eq hn j, Nat.div_mul_cancel (dvd_mul_of_dvd_left hdvd n.natAbs)]

private lemma chartAt_finiteBranchPt_symm_mem_range {m N : ℕ} {a : Fin N → ℂ} {hm : 0 < m}
    {hN : 0 < N} {ha : Function.Injective a} (ν : Fin N) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    (chartAt ℂ (finiteBranchPt hm hN ha ν)).symm z ∈ Set.range (affineIncl hm hN ha) := by
  have hzeta := chartAt_finiteBranchPt_symm_zeta (hm := hm) (hN := hN) (ha := ha) ν hz.1
  have hw := chartAt_finiteBranchPt_symm_wFun (hm := hm) (hN := hN) (ha := ha) ν hz.1
  have hright : chartAt ℂ (finiteBranchPt hm hN ha ν)
      ((chartAt ℂ (finiteBranchPt hm hN ha ν)).symm z) = z :=
    (chartAt ℂ _).right_inv (by rw [chartAt_finiteBranchPt_target]; exact hz.1)
  refine RiemannSurface.induction (hm := hm) (hN := hN) (ha := ha)
    (P := fun P ↦ zeta P = a ν + (finiteRadius ha : ℂ) * z ^ m →
      wFun P = z * finiteBranchCoeff hm ha ν * ∏ h ∈ Finset.univ.erase ν,
        Complex.exp ((1 / (m : ℂ)) * Complex.log (1 + (finiteRadius ha : ℂ) * z ^ m /
          (a ν - a h))) →
      chartAt ℂ (finiteBranchPt hm hN ha ν) P = z → P ∈ Set.range (affineIncl hm hN ha))
    (fun q _ _ _ ↦ ⟨q, rfl⟩) (fun k hk _ hch ↦ ?_) (fun β _ hwβ _ ↦ ?_) _ hzeta hw hright
  · exfalso
    rcases eq_or_ne k ν with rfl | hkν
    · rw [chartAt_finiteBranchPt_apply_center] at hch; exact hz.2 hch.symm
    · rw [zeta_finiteBranchPt] at hk
      have hnorm := congrArg (‖·‖) (show a k - a ν = (finiteRadius ha : ℂ) * z ^ m by
        linear_combination hk)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (finiteRadius_pos ha).le,
        norm_pow] at hnorm
      have hlt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz.1) hm.ne'
      nlinarith [two_mul_finiteRadius_lt ha hkν, finiteRadius_pos ha]
  · exfalso; rw [wFun_inftyPt] at hwβ
    exact (mul_ne_zero (mul_ne_zero hz.2 (finiteBranchCoeff_ne_zero hm ha ν))
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _)) hwβ.symm

private lemma simplexFinset_two_zero : simplexFinset 2 0 = {![0, 0]} := by
  ext f
  simp only [mem_simplexFinset, Fin.sum_univ_two, Finset.mem_singleton, funext_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

private lemma simplexFinsetOn_erase_one_two_one :
    simplexFinsetOn (Finset.univ.erase (1 : Fin 2)) 1 = {![1, 0]} := by
  ext f
  have her : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [mem_simplexFinsetOn, her, Finset.sum_singleton, Finset.mem_singleton]
  simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, h1⟩, h0⟩; exact ⟨h0, h1 (by decide)⟩
  · rintro ⟨h0, h1⟩; exact ⟨⟨fun h ↦ (h trivial).elim, fun _ ↦ h1⟩, h0⟩

/-! ### Section 5.2: Negative values of `n` (`\label{sect_rat2}`) -/

section NegativeN

variable {m N : ℕ} {a : Fin N → ℂ}

/-- For `n < 0` coprime to `m`, the residue of `Ω_i^{(j)}` at `P_{a_ν}` vanishes whenever `m ∤ j`
(Section 5.2, Eq. `\label{poleak}`). -/
theorem residue_omegaDiff_finiteBranchPt_of_not_dvd (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) {n : ℤ} (hn : n < 0) (hcop : Nat.Coprime n.natAbs m) (j : ℕ)
    (i ν : Fin N) (hdvd : ¬ m ∣ j) :
    (omegaDiff hm hN ha j n i).residue (finiteBranchPt hm hN ha ν) = 0 := by
  rw [omegaDiff_eq_superellipticForm, neg_mul_natAbs_eq hn j]
  exact residue_superellipticForm_finiteBranchPt_of_not_dvd (j * n.natAbs) ν (a i)
    (mt (dvd_mul_natAbs_iff hcop).mp hdvd)

/-- Exact residue of `Ω_i^{(j)}` at `P_{a_ν}` (`ν ≠ i`) when `n < 0` and `m ∣ j` (`j > 0`)
(Section 5.2, L1058). -/
theorem residue_omegaDiff_finiteBranchPt_ne (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {n : ℤ} (hn : n < 0) {j : ℕ} (hj : 0 < j) (hdvd : m ∣ j) {i ν : Fin N} (hνi : ν ≠ i) :
    (omegaDiff hm hN ha j n i).residue (finiteBranchPt hm hN ha ν) =
      finiteResidueNeSum m a ν (j * n.natAbs / m) (a i) := by
  have hq_pos : 0 < j * n.natAbs / m :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hj (Int.natAbs_pos.mpr hn.ne))
      (dvd_mul_of_dvd_left hdvd n.natAbs)) hm
  rw [omegaDiff_eq_superellipticForm, neg_mul_natAbs_eq_mul hn hdvd]
  exact residue_superellipticForm_finiteBranchPt_ne _ hq_pos ν (ha.ne hνi.symm)

/-- Exact residue of `Ω_ν^{(j)}` at `P_{a_ν}` when `n < 0` and `m ∣ j`
(Section 5.2, Eq. `\label{rationsol2}`). -/
theorem residue_omegaDiff_finiteBranchPt_eq (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {n : ℤ} (hn : n < 0) (j : ℕ) (hdvd : m ∣ j) (ν : Fin N) :
    (omegaDiff hm hN ha j n ν).residue (finiteBranchPt hm hN ha ν) =
      finiteResidueEqSum m a ν (j * n.natAbs / m) := by
  rw [omegaDiff_eq_superellipticForm, neg_mul_natAbs_eq_mul hn hdvd]
  exact residue_superellipticForm_finiteBranchPt_eq _ ν

private noncomputable def negRatFunc (a : Fin N → ℂ) (q : ℕ) (i : Fin N) (ζ : ℂ) : ℂ :=
  (∏ h : Fin N, (ζ - a h)) ^ (-(q : ℤ)) / (ζ - a i)

private lemma intervalIntegral_periodic_nat_mul {g : ℝ → ℂ} {T : ℝ}
    (hper : Function.Periodic g T) (hcont : Continuous g) (m : ℕ) :
    ∫ u in (0 : ℝ)..((m : ℝ) * T), g u = (m : ℂ) * ∫ u in (0 : ℝ)..T, g u := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), ih]
    have hkt : Function.Periodic g ((k : ℝ) * T) := by simpa [nsmul_eq_mul] using hper.nsmul k
    have hshift : ∫ u in ((k : ℝ) * T)..(((k : ℝ) + 1) * T), g u = ∫ u in (0 : ℝ)..T, g u := by
      rw [show ((k : ℝ) * T) = 0 + (k : ℝ) * T by ring,
        show (((k : ℝ) + 1) * T) = T + (k : ℝ) * T by ring,
        ← intervalIntegral.integral_comp_add_right g ((k : ℝ) * T)]
      exact intervalIntegral.integral_congr fun u _ ↦ hkt u
    rw [hshift]; push_cast; ring

private lemma analyticAt_negRatFunc {a : Fin N → ℂ} (q : ℕ) (i : Fin N) {z : ℂ}
    (hz : ∀ h : Fin N, z ≠ a h) : AnalyticAt ℂ (negRatFunc a q i) z := by
  have hprod_ana : AnalyticAt ℂ (fun w ↦ ∏ h : Fin N, (w - a h)) z :=
    Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_id.sub analyticAt_const
  have hprod_ne : (∏ h : Fin N, (z - a h)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun h _ ↦ sub_ne_zero.mpr (hz h)
  exact (hprod_ana.zpow hprod_ne).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (hz i))

private lemma circleIntegral_negRatFunc_eq (q : ℕ) (ν i : Fin N)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hν_in : a ν ∈ Metric.ball c R)
    (hrest_out : ∀ h : Fin N, h ≠ ν → a h ∉ Metric.closedBall c R) :
    (∮ ζ in C(c, R), negRatFunc a q i ζ) =
      2 * Real.pi * Complex.I * TauCeti.Contour.residue (negRatFunc a q i) (a ν) := by
  have hmero : MeromorphicOn (negRatFunc a q i) (Metric.closedBall c R) := fun z _ ↦
    ((Finset.analyticAt_fun_prod _ fun _ _ ↦
      analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-(q : ℤ))).div
      (analyticAt_id.sub analyticAt_const).meromorphicAt
  simpa using TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR {a ν}
    hmero (by simpa using hν_in) fun z hz hord ↦ by
      by_contra hne
      exact not_le_of_gt hord (analyticAt_negRatFunc q i fun h ↦ by
        rcases eq_or_ne h ν with rfl | hhν
        · simpa using hne
        · exact fun hza ↦ hrest_out h hhν (hza ▸ hz)).meromorphicOrderAt_nonneg

private lemma finiteBranch_chartCircle_ball (hm : 0 < m) (hN : 0 < N) {a₀ : Fin N → ℂ}
    (ha₀ : Function.Injective a₀) (ν : Fin N) :
    Metric.closedBall (chartAt ℂ (finiteBranchPt hm hN ha₀ ν) (finiteBranchPt hm hN ha₀ ν))
      (1 / 2) ⊆ (chartAt ℂ (finiteBranchPt hm hN ha₀ ν)).target := by
  rw [chartAt_finiteBranchPt_apply_center, chartAt_finiteBranchPt_target]
  exact Metric.closedBall_subset_ball (by norm_num)

private noncomputable def finiteBranchChartCircle (hm : 0 < m) (hN : 0 < N) {a₀ : Fin N → ℂ}
    (ha₀ : Function.Injective a₀) (ν : Fin N) : ClosedCurve (SuperellipticSurface hm hN ha₀) :=
  ClosedCurve.ofChartCircle (chartAt ℂ (finiteBranchPt hm hN ha₀ ν)) (chart_mem_maximalAtlas _)
    (by norm_num) (finiteBranch_chartCircle_ball hm hN ha₀ ν)

private lemma isAffineCurve_finiteBranchChartCircle (hm : 0 < m) (hN : 0 < N) {a₀ : Fin N → ℂ}
    (ha₀ : Function.Injective a₀) (ν : Fin N) :
    IsAffineCurve (finiteBranchChartCircle hm hN ha₀ ν) := by
  rw [isAffineCurve_iff, finiteBranchChartCircle, ClosedCurve.ofChartCircle_trace,
    chartAt_finiteBranchPt_apply_center]
  rintro _ ⟨z, hz, rfl⟩
  exact chartAt_finiteBranchPt_symm_mem_range ν
    ⟨Metric.closedBall_subset_ball (by norm_num) (Metric.sphere_subset_closedBall hz),
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)⟩

private lemma integral_deformClosedCurve_finiteBranchChartCircle (hm : 0 < m) (hN : 0 < N)
    {a₀ b : Fin N → ℂ} (ha₀ : Function.Injective a₀) (hb : Function.Injective b)
    (ν i : Fin N) (q : ℕ)
    (hb_ball : b ∈ Metric.ball a₀ (finiteRadius ha₀ * (1 / 2 : ℝ) ^ m / 2))
    (hclose : ∀ x ∈ (finiteBranchChartCircle hm hN ha₀ ν).trace, ∀ k : Fin N,
      ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖) :
    (deformClosedCurve (finiteBranchChartCircle hm hN ha₀ ν)
        (isAffineCurve_finiteBranchChartCircle hm hN ha₀ ν) hb hclose).integral
        (superellipticForm hm hN hb (-(↑(q * m) : ℤ)) (b i)) =
      2 * Real.pi * Complex.I * (m : ℂ) *
        TauCeti.Contour.residue (negRatFunc b q i) (b ν) := by
  let r₀ := finiteRadius ha₀; let R₀ := r₀ * (1 / 2 : ℝ) ^ m
  have hr₀_pos : 0 < r₀ := finiteRadius_pos ha₀
  have hR₀_pos : 0 < R₀ := mul_pos hr₀_pos (pow_pos (by norm_num) m)
  let γ₀ := finiteBranchChartCircle hm hN ha₀ ν
  let γb := deformClosedCurve γ₀ (isAffineCurve_finiteBranchChartCircle hm hN ha₀ ν) hb hclose
  have ha_eq : γb.a = 0 := by
    simp [γb, γ₀, finiteBranchChartCircle, deformClosedCurve_a, ClosedCurve.ofChartCircle_a]
  have hb_eq : γb.b = 2 * Real.pi := by
    simp [γb, γ₀, finiteBranchChartCircle, deformClosedCurve_b, ClosedCurve.ofChartCircle_b]
  have hzeta_eq : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      zeta (γb t) = circleMap (a₀ ν) R₀ ((m : ℝ) * t) := fun t ht ↦ by
    have ht' : t ∈ Set.Icc γ₀.a γ₀.b := by
      simpa [γ₀, finiteBranchChartCircle, ClosedCurve.ofChartCircle_a,
        ClosedCurve.ofChartCircle_b] using ht
    rw [zeta_deformClosedCurve γ₀ _ hb hclose ht']
    have hγ₀_eq : γ₀ t = (chartAt ℂ (finiteBranchPt hm hN ha₀ ν)).symm (circleMap 0 (1 / 2) t) := by
      have h := ClosedCurve.ofChartCircle_apply_eq_circleMap
        (chartAt ℂ (finiteBranchPt hm hN ha₀ ν)) (chart_mem_maximalAtlas _) (by norm_num)
        (finiteBranch_chartCircle_ball hm hN ha₀ ν) t
      rwa [chartAt_finiteBranchPt_apply_center] at h
    rw [hγ₀_eq, chartAt_finiteBranchPt_symm_zeta ν (by
      rw [mem_ball_zero_iff, norm_circleMap_zero]; norm_num)]
    simp only [circleMap, zero_add, mul_pow, R₀, r₀, ← Complex.exp_nat_mul]
    push_cast; rw [mul_assoc, mul_assoc (m : ℂ) (t : ℂ) Complex.I]
  have hbk_lt : ∀ k : Fin N, ‖b k - a₀ k‖ < R₀ / 2 := fun k ↦ by
    simpa [dist_eq_norm, R₀, r₀] using (dist_pi_lt_iff (half_pos hR₀_pos)).mp
      (Metric.mem_ball.mp hb_ball) k
  have hν_in : b ν ∈ Metric.ball (a₀ ν) R₀ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [hbk_lt ν]
  have hrest_out : ∀ h : Fin N, h ≠ ν → b h ∉ Metric.closedBall (a₀ ν) R₀ := fun h hhν hmem ↦ by
    have hdist : ‖b h - a₀ ν‖ ≤ R₀ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hmem
    have hR₀_le : R₀ ≤ r₀ := by
      have hp : ((1 / 2 : ℝ) ^ m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simpa [R₀] using mul_le_of_le_one_right hr₀_pos.le hp
    have hsep := two_mul_finiteRadius_lt ha₀ hhν
    have htri : ‖a₀ h - a₀ ν‖ ≤ ‖b h - a₀ h‖ + ‖b h - a₀ ν‖ := by
      rw [show a₀ h - a₀ ν = (b h - a₀ ν) - (b h - a₀ h) by ring]
      linarith [norm_sub_le (b h - a₀ ν) (b h - a₀ h)]
    linarith [hbk_lt h]
  have hcirc_ne : ∀ u : ℝ, ∀ h : Fin N, circleMap (a₀ ν) R₀ u ≠ b h := fun u h heq ↦ by
    rcases eq_or_ne h ν with h_eq | hhν
    · subst h_eq
      have h1 : ‖b h - a₀ h‖ = R₀ := by
        rw [← heq, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR₀_pos]
      linarith [hbk_lt h]
    · exact hrest_out h hhν (heq ▸ circleMap_mem_closedBall (a₀ ν) hR₀_pos.le u)
  let g : ℝ → ℂ := fun u ↦ deriv (circleMap (a₀ ν) R₀) u * negRatFunc b q i (circleMap (a₀ ν) R₀ u)
  have hcont_g : Continuous g := by
    have hcm : Continuous (circleMap (a₀ ν) R₀) := continuous_circleMap (a₀ ν) R₀
    have hd : Continuous (fun u ↦ deriv (circleMap (a₀ ν) R₀) u) := by
      have h : (fun u ↦ deriv (circleMap (a₀ ν) R₀) u) = fun u ↦ circleMap 0 R₀ u * Complex.I :=
        funext fun u ↦ deriv_circleMap (a₀ ν) R₀ u
      rw [h]; exact (continuous_circleMap 0 R₀).mul continuous_const
    refine hd.mul (Continuous.div ?_ (hcm.sub continuous_const)
      (fun u ↦ sub_ne_zero.mpr (hcirc_ne u i)))
    exact Continuous.zpow₀ (continuous_finsetProd _ fun h _ ↦ hcm.sub continuous_const) _
      fun u ↦ Or.inl (Finset.prod_ne_zero_iff.mpr fun h _ ↦ sub_ne_zero.mpr (hcirc_ne u h))
  have hInt_eq : γb.integral (superellipticForm hm hN hb (-(↑(q * m) : ℤ)) (b i)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (m : ℂ) * g ((m : ℝ) * t) := by
    rw [ClosedCurve.integral_def, ha_eq, hb_eq]
    have hint_g : IntervalIntegrable (fun t : ℝ ↦ (m : ℂ) * g ((m : ℝ) * t)) volume 0
        (2 * Real.pi) :=
      (continuous_const.mul
        (hcont_g.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hint_γb : IntervalIntegrable (γb.pullbackForm
        (superellipticForm hm hN hb (-(↑(q * m) : ℤ)) (b i))) volume 0 (2 * Real.pi) := by
      simpa [ha_eq, hb_eq] using γb.intervalIntegrable_pullbackForm fun x hx ↦ by
        obtain ⟨qb, rfl⟩ :=
          (isAffineCurve_iff _).mp (deformClosedCurve_trace_subset γ₀ _ hb hclose) hx
        exact holomorphicAt_superellipticForm_affineIncl qb _
          (by
            rw [← zeta_affineIncl (hm := hm) (hN := hN) (ha := hb) qb]
            exact zeta_ne_a_affineIncl qb i)
    have hpc := γb.piecewiseC1; rw [ha_eq, hb_eq] at hpc
    refine hpc.induction_on
      (P := fun u v ↦ Set.Icc u v ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) →
        ∫ t in u..v, γb.pullbackForm (superellipticForm hm hN hb (-(↑(q * m) : ℤ)) (b i)) t =
          ∫ t in u..v, (m : ℂ) * g ((m : ℝ) * t))
      (fun u v huv hpiece hsub ↦ ?_) (fun u v w huv hvw ih₁ ih₂ hsub ↦ ?_) Set.Subset.rfl
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton v)] with t htv ht_ioc
      rw [Set.uIoc_of_le huv.le] at ht_ioc
      have ht_ioo : t ∈ Set.Ioo u v := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 htv⟩
      have ht_icc : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := hsub (Set.Ioo_subset_Icc_self ht_ioo)
      have hγb_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γb t :=
        (hpiece.mdifferentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht_ioo)).mdifferentiableAt
          (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
      obtain ⟨qb, hqb⟩ := (isAffineCurve_iff _).mp (deformClosedCurve_trace_subset γ₀ _ hb hclose)
        (γb.apply_mem_trace (by simpa [ha_eq, hb_eq] using ht_icc))
      rw [superellipticForm_def, ClosedCurve.pullbackForm_smul,
        γb.pullbackForm_mvfderiv hγb_md (hqb ▸ mdifferentiableAt_zeta_affineIncl qb)]
      have hcomp_deriv :
          deriv (zeta ∘ γb) t = (m : ℂ) * deriv (circleMap (a₀ ν) R₀) ((m : ℝ) * t) := by
        have hev : (zeta ∘ γb) =ᶠ[𝓝 t] fun s ↦ circleMap (a₀ ν) R₀ ((m : ℝ) * s) :=
          Filter.eventually_of_mem (Filter.mem_of_superset (Icc_mem_nhds ht_ioo.1 ht_ioo.2) hsub)
            fun s hs ↦ hzeta_eq s hs
        rw [hev.deriv_eq]
        have hhd : HasDerivAt (fun s : ℝ ↦ circleMap (a₀ ν) R₀ ((m : ℝ) * s))
            ((m : ℝ) • deriv (circleMap (a₀ ν) R₀) ((m : ℝ) * t)) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * s) (m : ℝ) t := by
            simpa using (hasDerivAt_id t).const_mul (m : ℝ)
          have hcirc := hasDerivAt_circleMap (a₀ ν) R₀ ((m : ℝ) * t)
          have hsc : HasDerivAt (circleMap (a₀ ν) R₀ ∘ fun s : ℝ ↦ (m : ℝ) * s)
              ((m : ℝ) • (circleMap 0 R₀ ((m : ℝ) * t) * Complex.I)) t := hcirc.scomp t hlin
          rw [deriv_circleMap]; exact hsc
        rw [hhd.deriv, Complex.real_smul, Complex.ofReal_natCast]
      rw [hcomp_deriv, hzeta_eq t ht_icc]
      have hw_pow : wFun (γb t) ^ (-(↑(q * m) : ℤ)) =
          (∏ h : Fin N, (circleMap (a₀ ν) R₀ ((m : ℝ) * t) - b h)) ^ (-(q : ℤ)) := by
        rw [← hqb, zpow_neg, zpow_natCast, mul_comm q m, pow_mul, wFun_pow_m_affineIncl qb,
          hqb, hzeta_eq t ht_icc, zpow_neg, zpow_natCast]
      rw [hw_pow]; simp only [g, negRatFunc]; ring
    · have hsub₁ := (Set.Icc_subset_Icc_right hvw.le).trans hsub
      have hsub₂ := (Set.Icc_subset_Icc_left huv.le).trans hsub
      have hmono (x y : ℝ) (hxy : x < y) (hs : Set.Icc x y ⊆ Set.Icc (0 : ℝ) (2 * Real.pi)) :
          Set.uIcc x y ⊆ Set.uIcc (0 : ℝ) (2 * Real.pi) :=
        Set.uIcc_subset_uIcc
          (by
            simpa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using
              hs ⟨le_rfl, hxy.le⟩)
          (by
            simpa [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using
              hs ⟨hxy.le, le_rfl⟩)
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_γb.mono_set (hmono u v huv hsub₁)) (hint_γb.mono_set (hmono v w hvw hsub₂)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_g.mono_set (hmono u v huv hsub₁)) (hint_g.mono_set (hmono v w hvw hsub₂)),
        ih₁ hsub₁, ih₂ hsub₂]
  rw [hInt_eq]
  have hsub_int : ∫ t in (0 : ℝ)..(2 * Real.pi), (m : ℂ) * g ((m : ℝ) * t) =
      ∫ u in (0 : ℝ)..((m : ℝ) * (2 * Real.pi)), g u := by
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hsc := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := g) hmR
    simp only [mul_zero] at hsc
    rw [intervalIntegral.integral_const_mul, hsc, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, ← mul_assoc, mul_inv_cancel₀ hm0, one_mul]
  rw [hsub_int]
  have hper : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    dsimp only [g]; rw [deriv_circleMap, deriv_circleMap, periodic_circleMap, periodic_circleMap]
  rw [intervalIntegral_periodic_nat_mul hper hcont_g m]
  have hcirc_eq :
      (∫ u in (0 : ℝ)..(2 * Real.pi), g u) = ∮ ζ in C(a₀ ν, R₀), negRatFunc b q i ζ := by
    rw [circleIntegral]; refine intervalIntegral.integral_congr fun u _ ↦ by simp [g, smul_eq_mul]
  rw [hcirc_eq, circleIntegral_negRatFunc_eq q ν i hR₀_pos hν_in hrest_out]; ring

private lemma residue_superellipticForm_finiteBranchPt_eq_m_mul_negRatFunc (hm : 0 < m)
    (hN : 0 < N) (ha : Function.Injective a) (q : ℕ) (ν i : Fin N) :
    (superellipticForm hm hN ha (-(↑(q * m) : ℤ)) (a i)).residue (finiteBranchPt hm hN ha ν) =
      (m : ℂ) * TauCeti.Contour.residue (negRatFunc a q i) (a ν) := by
  have hclose : ∀ x ∈ (finiteBranchChartCircle hm hN ha ν).trace, ∀ k : Fin N,
      ‖a k - a k‖ < ‖zeta x - a k‖ := fun x hx k ↦ by
    obtain ⟨q₀, rfl⟩ :=
      (isAffineCurve_iff _).mp (isAffineCurve_finiteBranchChartCircle hm hN ha ν) hx
    rw [sub_self, norm_zero]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (zeta_ne_a_affineIncl q₀ k))
  have h1 := integral_deformClosedCurve_finiteBranchChartCircle hm hN ha ha ν i q
    (Metric.mem_ball_self (div_pos (mul_pos (finiteRadius_pos ha) (by positivity)) (by norm_num)))
    hclose
  rw [integral_deformClosedCurve_self] at h1
  have h2 : (finiteBranchChartCircle hm hN ha ν).integral
        (superellipticForm hm hN ha (-(↑(q * m) : ℤ)) (a i)) =
      2 * Real.pi * Complex.I *
        (superellipticForm hm hN ha (-(↑(q * m) : ℤ)) (a i)).residue
          (finiteBranchPt hm hN ha ν) := by
    refine ClosedCurve.integral_ofChartCircle_eq_two_pi_I_mul_residue
      (chartAt ℂ (finiteBranchPt hm hN ha ν)) (chart_mem_maximalAtlas _) (mem_chart_source ℂ _)
      (by norm_num) (finiteBranch_chartCircle_ball hm hN ha ν)
      (meromorphicAt_superellipticForm _ _ _) ?_
    rintro y ⟨w, hw, rfl⟩
    rw [chartAt_finiteBranchPt_apply_center] at hw
    obtain ⟨q', hq'⟩ := chartAt_finiteBranchPt_symm_mem_range (hm := hm) (hN := hN) (ha := ha) ν
      ⟨Metric.closedBall_subset_ball (by norm_num) hw.1, hw.2⟩
    rw [← hq']
    exact holomorphicAt_superellipticForm_affineIncl q' _
      (by
        rw [← zeta_affineIncl (hm := hm) (hN := hN) (ha := ha) q']
        exact zeta_ne_a_affineIncl q' i)
  rw [h2] at h1
  exact mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination h1)

/-- **Sum of residues vanishes (Section 5.2, L1054)**: for `n < 0` coprime to `m` and `j > 0`,
the sum of residues of `Ω_i^{(j)}` over all finite branch points `P_{a_ν}` is zero. -/
theorem sum_residue_omegaDiff_finiteBranchPt_eq_zero (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) {n : ℤ} (hn : n < 0) (hcop : Nat.Coprime n.natAbs m) {j : ℕ}
    (hj : 0 < j) (i : Fin N) :
    ∑ ν : Fin N, (omegaDiff hm hN ha j n i).residue (finiteBranchPt hm hN ha ν) = 0 := by
  by_cases hdvd : m ∣ j
  · let q := j * n.natAbs / m
    have hq_pos : 0 < q :=
      Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hj (Int.natAbs_pos.mpr hn.ne))
        (dvd_mul_of_dvd_left hdvd n.natAbs)) hm
    have hterm : ∀ ν : Fin N,
        (omegaDiff hm hN ha j n i).residue (finiteBranchPt hm hN ha ν) =
          (m : ℂ) * TauCeti.Contour.residue (negRatFunc a q i) (a ν) := fun ν ↦ by
      rw [omegaDiff_eq_superellipticForm, neg_mul_natAbs_eq_mul hn hdvd]
      exact residue_superellipticForm_finiteBranchPt_eq_m_mul_negRatFunc hm hN ha q ν i
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_zero : ∑ ν : Fin N, TauCeti.Contour.residue (negRatFunc a q i) (a ν) = 0 := by
      rw [(Finset.sum_image fun x _ y _ hxy ↦ ha hxy).symm]
      have hR_bound : ∀ R : ℝ, 2 * inftyRadius a ≤ R →
          ‖2 * Real.pi * Complex.I *
              ∑ s ∈ Finset.univ.image a, TauCeti.Contour.residue (negRatFunc a q i) s‖ ≤
            (2 * Real.pi * 2 ^ (q * N + 1)) / R := by
        intro R hR
        have hR_pos : 0 < R := by linarith [inftyRadius_pos a]
        have hmero : MeromorphicOn (negRatFunc a q i) (Metric.closedBall 0 R) := fun z _ ↦
          ((Finset.analyticAt_fun_prod _ fun _ _ ↦
            analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-(q : ℤ))).div
            (analyticAt_id.sub analyticAt_const).meromorphicAt
        have hS_sub : ((Finset.univ.image a : Finset ℂ) : Set ℂ) ⊆ Metric.ball 0 R := by
          intro z hz
          obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
          rw [mem_ball_zero_iff]; linarith [norm_add_two_lt_inftyRadius a h, inftyRadius_pos a]
        have hsupp : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
            _root_.meromorphicOrderAt (negRatFunc a q i) z < 0 → z ∈ Finset.univ.image a := by
          intro z _ hord; by_contra hz
          have hana := analyticAt_negRatFunc (a := a) q i fun h hza ↦
            hz (Finset.mem_image.mpr ⟨h, Finset.mem_univ h, hza.symm⟩)
          exact not_le_of_gt hord hana.meromorphicOrderAt_nonneg
        rw [← TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
          hR_pos (Finset.univ.image a) hmero hS_sub hsupp]
        have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) R,
            ‖negRatFunc a q i z‖ ≤ 2 ^ (q * N + 1) / R ^ 2 := by
          intro z hz
          have hz_norm : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
          have hsub_ge : ∀ h : Fin N, R / 2 ≤ ‖z - a h‖ := fun h ↦ by
            linarith [norm_add_two_lt_inftyRadius a h, norm_sub_norm_le z (a h)]
          have hprod_ge : (R / 2) ^ N ≤ ‖∏ h : Fin N, (z - a h)‖ := by
            have hconst : (∏ _h : Fin N, (R / 2)) = (R / 2) ^ N := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [norm_prod, ← hconst]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun h _ ↦ hsub_ge h)
          have hqN : 1 ≤ q * N := Nat.mul_pos hq_pos hN
          have hR_ge1 : 1 ≤ R := by linarith [one_lt_inftyRadius a]
          have hden_ge : (R / 2) ^ (q * N + 1) ≤
              ‖∏ h : Fin N, (z - a h)‖ ^ q * ‖z - a i‖ := by
            rw [pow_succ, mul_comm q N, pow_mul]
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) hprod_ge q) (hsub_ge i)
              (by positivity) (by positivity)
          have hden_pos : 0 < ‖∏ h : Fin N, (z - a h)‖ ^ q * ‖z - a i‖ :=
            lt_of_lt_of_le (by positivity) hden_ge
          rw [negRatFunc, zpow_neg, zpow_natCast, norm_div, norm_inv, norm_pow,
            div_eq_mul_inv, ← mul_inv, ← one_div, div_le_div_iff₀ hden_pos (pow_pos hR_pos 2),
            one_mul]
          have hpow_le : R ^ 2 ≤ R ^ (q * N + 1) := pow_le_pow_right₀ hR_ge1 (by omega)
          have hmul : (R / 2) ^ (q * N + 1) * 2 ^ (q * N + 1) = R ^ (q * N + 1) := by
            rw [div_pow, div_mul_cancel₀ _ (by positivity)]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (q * N + 1)]
        calc ‖∮ z in C(0, R), negRatFunc a q i z‖
            ≤ 2 * Real.pi * R * (2 ^ (q * N + 1) / R ^ 2) :=
              circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le hpt
          _ = (2 * Real.pi * 2 ^ (q * N + 1)) / R := by field_simp [hR_pos.ne']
      by_contra hne
      let L := ‖2 * Real.pi * Complex.I *
          ∑ s ∈ Finset.univ.image a, TauCeti.Contour.residue (negRatFunc a q i) s‖
      have hL_pos : 0 < L := norm_pos_iff.mpr (mul_ne_zero two_pi_I_ne_zero hne)
      let R := max (2 * inftyRadius a) ((2 * Real.pi * 2 ^ (q * N + 1)) / L + 1)
      have hR_pos : 0 < R := lt_of_lt_of_le (mul_pos two_pos (inftyRadius_pos a)) (le_max_left _ _)
      have h1 := hR_bound R (le_max_left _ _)
      have h2 : (2 * Real.pi * 2 ^ (q * N + 1)) / L < R :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have h3 : (2 * Real.pi * 2 ^ (q * N + 1)) / R < L :=
        (div_lt_iff₀ hR_pos).mpr (by linarith [(div_lt_iff₀ hL_pos).mp h2])
      linarith
    rw [hsum_zero, mul_zero]
  · exact Finset.sum_eq_zero fun ν _ ↦
      residue_omegaDiff_finiteBranchPt_of_not_dvd hm hN ha hn hcop j i ν hdvd

/-- Explicit sum identity for `finiteResidueNeSum` and `finiteResidueEqSum` (Section 5.2, L1054). -/
theorem sum_finiteResidue_eq_zero (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {q : ℕ} (hq : 0 < q) (i : Fin N) :
    finiteResidueEqSum m a i q +
      ∑ ν ∈ Finset.univ.erase i, finiteResidueNeSum m a ν q (a i) = 0 := by
  have hsum := sum_residue_omegaDiff_finiteBranchPt_eq_zero hm hN ha (n := -1) (by norm_num)
    (by simp) (j := q * m) (Nat.mul_pos hq hm) i
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum
  have hdvd : m ∣ q * m := ⟨q, mul_comm q m⟩
  have hq_eq : q * m * (-1 : ℤ).natAbs / m = q := by
    simp only [Int.natAbs_neg, Int.natAbs_one, mul_one, Nat.mul_div_cancel q hm]
  rw [residue_omegaDiff_finiteBranchPt_eq hm hN ha (by norm_num) (q * m) hdvd i, hq_eq] at hsum
  convert hsum using 2
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [residue_omegaDiff_finiteBranchPt_ne hm hN ha (by norm_num) (Nat.mul_pos hq hm) hdvd
    (Finset.ne_of_mem_erase hν), hq_eq]

/-! #### Rational Schlesinger matrices (`\label{ratSchlesinger}`) -/

/-- Rational upper-triangular Schlesinger matrix `B^{(i)}(a)` for `n < 0`
(Eq. `\label{ratSchlesinger}`, L1045–1066). -/
noncomputable def ratSchlesingerMatrix {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (c : ℕ → Fin N → ℂ) (a : Fin N → ℂ) (i : Fin N) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun k l : Fin p ↦
    if (k : ℕ) < (l : ℕ) then
      if m ∣ ((l : ℕ) - (k : ℕ)) then
        ∑ ν : Fin N, c ((l : ℕ) - (k : ℕ)) ν *
          if ν = i then finiteResidueEqSum m a ν (((l : ℕ) - (k : ℕ)) * n.natAbs / m)
          else finiteResidueNeSum m a ν (((l : ℕ) - (k : ℕ)) * n.natAbs / m) (a i)
      else 0
    else if k = l then exponent θ n m k i else 0

theorem ratSchlesingerMatrix_def {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (c : ℕ → Fin N → ℂ) (a : Fin N → ℂ) (i : Fin N) :
    ratSchlesingerMatrix m p θ n c a i = Matrix.of fun k l : Fin p ↦
      if (k : ℕ) < (l : ℕ) then
        if m ∣ ((l : ℕ) - (k : ℕ)) then
          ∑ ν : Fin N, c ((l : ℕ) - (k : ℕ)) ν *
            if ν = i then finiteResidueEqSum m a ν (((l : ℕ) - (k : ℕ)) * n.natAbs / m)
            else finiteResidueNeSum m a ν (((l : ℕ) - (k : ℕ)) * n.natAbs / m) (a i)
        else 0
      else if k = l then exponent θ n m k i else 0 := by rfl

theorem ratSchlesingerMatrix_apply {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (c : ℕ → Fin N → ℂ) (a : Fin N → ℂ) (i : Fin N) (k l : Fin p) :
    ratSchlesingerMatrix m p θ n c a i k l =
      if (k : ℕ) < (l : ℕ) then
        if m ∣ ((l : ℕ) - (k : ℕ)) then
          ∑ ν : Fin N, c ((l : ℕ) - (k : ℕ)) ν *
            if ν = i then finiteResidueEqSum m a ν (((l : ℕ) - (k : ℕ)) * n.natAbs / m)
            else finiteResidueNeSum m a ν (((l : ℕ) - (k : ℕ)) * n.natAbs / m) (a i)
        else 0
      else if k = l then exponent θ n m k i else 0 := by rfl

@[simp] theorem ratSchlesingerMatrix_apply_of_lt {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (c : ℕ → Fin N → ℂ) (a : Fin N → ℂ) (i : Fin N) {k l : Fin p} (h : l < k) :
    ratSchlesingerMatrix m p θ n c a i k l = 0 := by
  rw [ratSchlesingerMatrix_apply]; simp [not_lt.mpr (Fin.lt_def.mp h).le, ne_of_gt h]

@[simp] theorem ratSchlesingerMatrix_apply_diag {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (c : ℕ → Fin N → ℂ) (a : Fin N → ℂ) (i : Fin N) {k l : Fin p} (h : k = l) :
    ratSchlesingerMatrix m p θ n c a i k l = exponent θ n m k i := by
  subst h; simp [ratSchlesingerMatrix_apply]

theorem ratSchlesingerMatrix_apply_of_gt {N : ℕ} (m p : ℕ) (θ : Fin N → ℂ) (n : ℤ)
    (c : ℕ → Fin N → ℂ) (a : Fin N → ℂ) (i : Fin N) {k l : Fin p} (h : k < l) :
    ratSchlesingerMatrix m p θ n c a i k l =
      if m ∣ ((l : ℕ) - (k : ℕ)) then
        ∑ ν : Fin N, c ((l : ℕ) - (k : ℕ)) ν *
          if ν = i then finiteResidueEqSum m a ν (((l : ℕ) - (k : ℕ)) * n.natAbs / m)
          else finiteResidueNeSum m a ν (((l : ℕ) - (k : ℕ)) * n.natAbs / m) (a i)
      else 0 := by
  rw [ratSchlesingerMatrix_apply]; simp [Fin.lt_def.mp h]

/-- Choosing all coefficients `c_j^ν = c_j` independent of `ν` yields a diagonal
`ratSchlesingerMatrix` (Section 5.2, L1054). -/
theorem ratSchlesingerMatrix_offDiag_eq_zero_of_const (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) {n : ℤ} (hn : n < 0)
    (c₀ : ℕ → ℂ) (i : Fin N) {k l : Fin p} (hkl : k ≠ l) :
    ratSchlesingerMatrix m p θ n (fun d _ ↦ c₀ d) a i k l = 0 := by
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · rw [ratSchlesingerMatrix_apply_of_gt m p θ n _ a i hlt]
    split_ifs with hdvd
    · set d := (l : ℕ) - (k : ℕ)
      have hq_pos : 0 < d * n.natAbs / m :=
        Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt (Fin.lt_def.mp hlt))
          (Int.natAbs_pos.mpr hn.ne)) (dvd_mul_of_dvd_left hdvd n.natAbs)) hm
      rw [← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hsum_er : ∑ ν ∈ Finset.univ.erase i,
          (if ν = i then finiteResidueEqSum m a ν (d * n.natAbs / m)
            else finiteResidueNeSum m a ν (d * n.natAbs / m) (a i)) =
          ∑ ν ∈ Finset.univ.erase i, finiteResidueNeSum m a ν (d * n.natAbs / m) (a i) :=
        Finset.sum_congr rfl fun ν hν ↦ by simp [Finset.ne_of_mem_erase hν]
      rw [hsum_er, sum_finiteResidue_eq_zero hm hN ha hq_pos i, mul_zero]
    · rfl
  · exact ratSchlesingerMatrix_apply_of_lt m p θ n _ a i hgt

/-- Evaluating `schlesingerMatrix` on `∑ ν, (c_d^ν / (2πi)) • γ_ν` reproduces
`ratSchlesingerMatrix` (Eqs. `\label{contour}`, `\label{ratSchlesinger}`). -/
theorem ratSchlesingerMatrix_eq_schlesingerMatrix_of_smallCircles (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) {n : ℤ} (hn : n < 0)
    (hcop : Nat.Coprime n.natAbs m) (c : ℕ → Fin N → ℂ)
    (γν : Fin N → ClosedCurve (SuperellipticSurface hm hN ha))
    (hγν : ∀ (ν : Fin N) (k : ℤ) (i : Fin N),
      (γν ν).integral (superellipticForm hm hN ha k (a i)) =
        2 * Real.pi * Complex.I *
          (superellipticForm hm hN ha k (a i)).residue (finiteBranchPt hm hN ha ν)) :
    ratSchlesingerMatrix m p θ n c a =
      schlesingerMatrix hm hN ha p θ n
        (fun d ↦ ∑ ν : Fin N, Finsupp.single (γν ν) (c d ν / (2 * Real.pi * Complex.I))) := by
  funext i; ext k l
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [ratSchlesingerMatrix_apply_of_gt m p θ n c a i hkl,
      schlesingerMatrix_apply_of_gt hm hN ha p θ n _ i hkl, map_sum]
    set d := (l : ℕ) - (k : ℕ)
    have hd_pos : 0 < d := Nat.sub_pos_of_lt (Fin.lt_def.mp hkl)
    by_cases hdvd : m ∣ d
    · simp only [hdvd, ↓reduceIte]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have hcancel : c d ν / (2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I *
          (omegaDiff hm hN ha d n i).residue (finiteBranchPt hm hN ha ν)) =
          c d ν * (omegaDiff hm hN ha d n i).residue (finiteBranchPt hm hN ha ν) := by
        field_simp [two_pi_I_ne_zero]
      rw [ComplexCycle.integral_single, omegaDiff_eq_superellipticForm, hγν ν _ i,
        ← omegaDiff_eq_superellipticForm, hcancel]
      split_ifs with hνi
      · subst hνi; rw [residue_omegaDiff_finiteBranchPt_eq hm hN ha hn d hdvd ν]
      · rw [residue_omegaDiff_finiteBranchPt_ne hm hN ha hn hd_pos hdvd hνi]
    · simp only [hdvd, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [ComplexCycle.integral_single, omegaDiff_eq_superellipticForm, hγν ν _ i,
        ← omegaDiff_eq_superellipticForm,
        residue_omegaDiff_finiteBranchPt_of_not_dvd hm hN ha hn hcop d i ν hdvd,
        mul_zero, mul_zero]
  · simp
  · simp [hlk]

/-- Existence of affine `1`-cycles realizing `ratSchlesingerMatrix` as `schlesingerMatrix`
(Eqs. `\label{contour}`, `\label{ratSchlesinger}`). -/
theorem ratSchlesingerMatrix_eq_schlesingerMatrix (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) (p : ℕ) (θ : Fin N → ℂ) {n : ℤ} (hn : n < 0)
    (hcop : Nat.Coprime n.natAbs m) (c : ℕ → Fin N → ℂ) :
    ∃ γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha),
      (∀ d : ℕ, IsAffineCycle (γ d)) ∧
      ratSchlesingerMatrix m p θ n c a = schlesingerMatrix hm hN ha p θ n γ := by
  have hex : ∀ ν : Fin N, ∃ γ₀ : ClosedCurve (SuperellipticSurface hm hN ha),
      γ₀.trace ⊆ Set.range (affineIncl hm hN ha) ∧
      ∀ (k : ℤ) (i : Fin N), γ₀.integral (superellipticForm hm hN ha k (a i)) =
        2 * Real.pi * Complex.I *
          (superellipticForm hm hN ha k (a i)).residue (finiteBranchPt hm hN ha ν) := fun ν ↦ by
    obtain ⟨γ₀, htr, _, hint⟩ := exists_smallCircle_finiteBranchPt hm hN ha ν (finiteRadius_pos ha)
    refine ⟨γ₀, htr, fun k i ↦ hint k ?_⟩
    rcases eq_or_ne i ν with rfl | hiν
    · exact Or.inl rfl
    · exact Or.inr (by linarith [two_mul_finiteRadius_lt ha hiν, finiteRadius_pos ha])
  choose γν htr hγν using hex
  refine ⟨fun d ↦ ∑ ν : Fin N, Finsupp.single (γν ν) (c d ν / (2 * Real.pi * Complex.I)),
    fun d ↦ (isAffineCycle_iff _).mpr ((ComplexCycle.trace_sum_subset Finset.univ _).trans
      (Set.iUnion₂_subset fun ν _ ↦ (ComplexCycle.trace_single_subset (γν ν) _).trans (htr ν))),
    ratSchlesingerMatrix_eq_schlesingerMatrix_of_smallCircles hm hN ha p θ hn hcop c γν hγν⟩

/-- **Theorem 4 of Dragović–Gontsov–Shramchenko (`\label{ratSchlesinger}`)**:
`ratSchlesingerMatrix` solves the Schlesinger system on the configuration space of distinct
branch points `{a : Fin N → ℂ | Function.Injective a}`. -/
theorem isSchlesingerSolution_ratSchlesingerMatrix (hm : 0 < m) (hN : 0 < N) (p : ℕ)
    (θ : Fin N → ℂ) {n : ℤ} (hn : n < 0) (c : ℕ → Fin N → ℂ) :
    IsSchlesingerSolution {a : Fin N → ℂ | Function.Injective a}
      (ratSchlesingerMatrix m p θ n c) := by
  refine isSchlesingerSolution_of_local_agree fun a₀ ha₀ ↦ ?_
  let γν := finiteBranchChartCircle hm hN ha₀
  let γ : ℕ → ComplexCycle (SuperellipticSurface hm hN ha₀) := fun d ↦
    if m ∣ d then ∑ ν : Fin N, Finsupp.single (γν ν) (c d ν / (2 * Real.pi * Complex.I)) else 0
  have hγ_aff : ∀ d ∈ Finset.Icc 1 (p - 1), IsAffineCycle (γ d) := fun d _ ↦ by
    dsimp only [γ]; split_ifs
    · exact (isAffineCycle_iff _).mpr ((ComplexCycle.trace_sum_subset Finset.univ _).trans
        (Set.iUnion₂_subset fun ν _ ↦ (ComplexCycle.trace_single_subset (γν ν) _).trans
          ((isAffineCurve_iff _).mp (isAffineCurve_finiteBranchChartCircle hm hN ha₀ ν))))
    · simp
  obtain ⟨D, B, hD_open, ha₀D, hD_inj, hD_close, _, hB_eq, hB_schl⟩ :=
    schlesingerMatrix_isSchlesingerSolution hm hN ha₀ p θ n γ hγ_aff
  let ε := finiteRadius ha₀ * (1 / 2 : ℝ) ^ m / 2
  have hε_pos : 0 < ε := div_pos (mul_pos (finiteRadius_pos ha₀) (by positivity)) (by norm_num)
  have hγν_inj : Function.Injective γν := fun ν₁ ν₂ heq ↦ by
    have hζ := congrArg zeta (congrFun (congrArg (fun g : ClosedCurve _ ↦ (g : ℝ → _)) heq) 0)
    have hval (ν : Fin N) : zeta (γν ν 0) = a₀ ν + (finiteRadius ha₀ : ℂ) * ((1 / 2 : ℂ) ^ m) := by
      have h1 := ClosedCurve.ofChartCircle_apply_eq_circleMap
        (chartAt ℂ (finiteBranchPt hm hN ha₀ ν)) (chart_mem_maximalAtlas _) (by norm_num)
        (finiteBranch_chartCircle_ball hm hN ha₀ ν) 0
      have hcm0 : circleMap (0 : ℂ) (1 / 2) 0 = (1 / 2 : ℂ) := by simp [circleMap]
      rw [chartAt_finiteBranchPt_apply_center, hcm0] at h1
      change zeta (ClosedCurve.ofChartCircle _ _ _ _ 0) = _
      rw [h1, chartAt_finiteBranchPt_symm_zeta ν (by rw [mem_ball_zero_iff]; norm_num)]
    rw [hval ν₁, hval ν₂, add_right_cancel_iff] at hζ; exact ha₀ hζ
  refine ⟨D ∩ Metric.ball a₀ ε, B, hD_open.inter Metric.isOpen_ball,
    ⟨ha₀D, Metric.mem_ball_self hε_pos⟩,
    (isSchlesingerSolution_iff _ _).mpr fun b hb ↦
      (isSchlesingerSolution_iff _ _).mp hB_schl b hb.1, fun b hb ↦ ?_⟩
  rw [hB_eq b hb.1 (hD_inj b hb.1) (hD_close b hb.1)]
  funext i'; ext k' l'
  rcases lt_trichotomy k' l' with hk'l' | rfl | hl'k'
  · set d := (l' : ℕ) - (k' : ℕ)
    have hd_pos : 0 < d := Nat.sub_pos_of_lt (Fin.lt_def.mp hk'l')
    have hd_mem : d ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩
    rw [ratSchlesingerMatrix_apply_of_gt m p θ n c b i' hk'l',
      schlesingerMatrix_apply_of_gt hm hN (hD_inj b hb.1) p θ n _ i' hk'l']
    simp only [d, hd_mem, ↓reduceDIte]
    by_cases hdvd : m ∣ d
    · classical
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), integral_deformComplexCycle_eq_sum]
      have hΓ_val (ν : Fin N) : (γ d) (γν ν) = c d ν / (2 * Real.pi * Complex.I) := by
        simp only [γ, hdvd, ↓reduceIte, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single ν (fun μ _ hμν ↦ Finsupp.single_eq_of_ne (hγν_inj.ne hμν).symm)
          (fun h ↦ (h (Finset.mem_univ ν)).elim), Finsupp.single_eq_same]
      have hsupp_sub : (γ d).support ⊆ Finset.univ.image γν := by
        intro g hg
        simp only [γ, hdvd, ↓reduceIte, Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hg
        by_contra hnot; apply hg
        exact Finset.sum_eq_zero fun ν _ ↦ Finsupp.single_eq_of_ne fun h ↦
          hnot (Finset.mem_image.mpr ⟨ν, Finset.mem_univ ν, h.symm⟩)
      have hbij : ∑ g ∈ (γ d).support.attach,
          (γ d) g.1 * (deformClosedCurve g.1
            ((isAffineCurve_iff _).mpr fun x hx ↦ (isAffineCycle_iff _).mp (hγ_aff d hd_mem)
              (ComplexCycle.mem_trace_iff.mpr ⟨g.1, g.2, hx⟩))
            (hD_inj b hb.1)
            (fun x hx k ↦ hD_close b hb.1 d hd_mem x
              (ComplexCycle.mem_trace_iff.mpr ⟨g.1, g.2, hx⟩) k)).integral
            (omegaDiff hm hN (hD_inj b hb.1) d n i') =
          ∑ ν ∈ Finset.univ.filter (fun ν ↦ γν ν ∈ (γ d).support),
            c d ν * if ν = i' then finiteResidueEqSum m b ν (d * n.natAbs / m)
            else finiteResidueNeSum m b ν (d * n.natAbs / m) (b i') := by
        refine Finset.sum_bij (fun g _ ↦ (Finset.mem_image.mp (hsupp_sub g.2)).choose)
          (fun g _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [(Finset.mem_image.mp (hsupp_sub g.2)).choose_spec.2]; exact g.2⟩)
          (fun g₁ _ g₂ _ heq ↦ Subtype.ext (by
            rw [← (Finset.mem_image.mp (hsupp_sub g₁.2)).choose_spec.2,
              ← (Finset.mem_image.mp (hsupp_sub g₂.2)).choose_spec.2, heq]))
          (fun ν hν ↦ ⟨⟨γν ν, (Finset.mem_filter.mp hν).2⟩, Finset.mem_attach _ _,
            hγν_inj (Finset.mem_image.mp (hsupp_sub (Finset.mem_filter.mp hν).2)).choose_spec.2⟩)
          (fun g _ ↦ ?_)
        set ν := (Finset.mem_image.mp (hsupp_sub g.2)).choose
        have hν_eq : γν ν = g.1 := (Finset.mem_image.mp (hsupp_sub g.2)).choose_spec.2
        have hg_aff : IsAffineCurve g.1 :=
          (isAffineCurve_iff _).mpr fun x hx ↦ (isAffineCycle_iff _).mp (hγ_aff d hd_mem)
            (ComplexCycle.mem_trace_iff.mpr ⟨g.1, g.2, hx⟩)
        have hg_cl : ∀ x ∈ g.1.trace, ∀ k : Fin N, ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖ :=
          fun x hx k ↦ hD_close b hb.1 d hd_mem x
            (ComplexCycle.mem_trace_iff.mpr ⟨g.1, g.2, hx⟩) k
        have hcl_ν : ∀ x ∈ (γν ν).trace, ∀ k : Fin N, ‖b k - a₀ k‖ < ‖zeta x - a₀ k‖ :=
          fun x hx k ↦ hg_cl x (hν_eq ▸ hx) k
        have hint := integral_deformClosedCurve_finiteBranchChartCircle hm hN ha₀ (hD_inj b hb.1)
          ν i' (d * n.natAbs / m) hb.2 hcl_ν
        have hres_eq := residue_superellipticForm_finiteBranchPt_eq_m_mul_negRatFunc hm hN
          (hD_inj b hb.1) (d * n.natAbs / m) ν i'
        have hω_eq : omegaDiff hm hN (hD_inj b hb.1) d n i' =
            superellipticForm hm hN (hD_inj b hb.1) (-(↑(d * n.natAbs / m * m) : ℤ)) (b i') := by
          rw [omegaDiff_eq_superellipticForm, neg_mul_natAbs_eq_mul hn hdvd]
        have hcurve_eq : (deformClosedCurve g.1 hg_aff (hD_inj b hb.1) hg_cl).integral
            (omegaDiff hm hN (hD_inj b hb.1) d n i') =
            2 * Real.pi * Complex.I *
              (omegaDiff hm hN (hD_inj b hb.1) d n i').residue
                (finiteBranchPt hm hN (hD_inj b hb.1) ν) := by
          rw [hω_eq, hres_eq, ← mul_assoc, ← hint]
          refine integral_congr_curve
            (by rw [deformClosedCurve_a, deformClosedCurve_a, ← hν_eq])
            (by rw [deformClosedCurve_b, deformClosedCurve_b, ← hν_eq]) (fun t ht ↦ ?_) _
          have ht1 : t ∈ Set.Icc g.1.a g.1.b := by
            rwa [deformClosedCurve_a, deformClosedCurve_b] at ht
          have ht2 : t ∈ Set.Icc (γν ν).a (γν ν).b := by simpa [hν_eq] using ht1
          refine affineIncl_eq_of_zeta_wFun
            ((isAffineCurve_iff _).mp
              (deformClosedCurve_trace_subset g.1 hg_aff (hD_inj b hb.1) hg_cl)
              (ClosedCurve.apply_mem_trace _ (by simpa using ht1)))
            ((isAffineCurve_iff _).mp
              (deformClosedCurve_trace_subset (γν ν)
                (isAffineCurve_finiteBranchChartCircle hm hN ha₀ ν) (hD_inj b hb.1) hcl_ν)
              (ClosedCurve.apply_mem_trace _ (by simpa using ht2)))
            (by
              rw [zeta_deformClosedCurve g.1 hg_aff (hD_inj b hb.1) hg_cl ht1,
                zeta_deformClosedCurve (γν ν) _ (hD_inj b hb.1) hcl_ν ht2, ← hν_eq])
            (by
              rw [wFun_deformClosedCurve g.1 hg_aff (hD_inj b hb.1) hg_cl ht1,
                wFun_deformClosedCurve (γν ν) _ (hD_inj b hb.1) hcl_ν ht2, ← hν_eq])
        have hcancel : c d ν / (2 * Real.pi * Complex.I) * (2 * Real.pi * Complex.I *
            (omegaDiff hm hN (hD_inj b hb.1) d n i').residue
              (finiteBranchPt hm hN (hD_inj b hb.1) ν)) =
            c d ν * (omegaDiff hm hN (hD_inj b hb.1) d n i').residue
              (finiteBranchPt hm hN (hD_inj b hb.1) ν) := by
          field_simp [two_pi_I_ne_zero]
        rw [hcurve_eq, ← hν_eq, hΓ_val ν, hcancel]
        split_ifs with hνi'
        · subst hνi'; rw [residue_omegaDiff_finiteBranchPt_eq hm hN (hD_inj b hb.1) hn d hdvd ν]
        · rw [residue_omegaDiff_finiteBranchPt_ne hm hN (hD_inj b hb.1) hn hd_pos hdvd hνi']
      symm; rw [hbij]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ν _ hnot ↦ ?_
      have h0 : (γ d) (γν ν) = 0 := Finsupp.notMem_support_iff.mp fun h ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ν, h⟩)
      rw [hΓ_val ν, div_eq_zero_iff] at h0; rw [h0.resolve_right two_pi_I_ne_zero, zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd), integral_deformComplexCycle_eq_sum]
      have hγd0 : (γ d).support = ∅ := by simp [γ, hdvd]
      exact (Finset.sum_eq_zero fun g _ ↦ by
        have hg : g.1 ∈ (∅ : Finset _) := hγd0 ▸ g.2
        exact absurd hg (Finset.notMem_empty _)).symm
  · simp
  · simp [hl'k']

/-! #### Rational `ratS` and Corollary 12 (`\label{cor_rat2}`, Eq. `\label{Sj}`) -/

/-- The rational function `S_j(z)` appearing in the upper-triangular matrix `M(z)` of Corollary 12
(Eq. `\label{Sj}`). -/
noncomputable def ratS {N : ℕ} (m : ℕ) (a : Fin N → ℂ) (n : ℤ) (c : ℕ → Fin N → ℂ)
    (j : ℕ) (z : ℂ) : ℂ :=
  if m ∣ j then
    -((m : ℂ) / ((j : ℂ) * (n : ℂ))) *
      ∑ ν : Fin N, c j ν * finiteResidueNeSum m a ν (j * n.natAbs / m) z
  else 0

theorem ratS_def {N : ℕ} (m : ℕ) (a : Fin N → ℂ) (n : ℤ) (c : ℕ → Fin N → ℂ) (j : ℕ) (z : ℂ) :
    ratS m a n c j z =
      if m ∣ j then
        -((m : ℂ) / ((j : ℂ) * (n : ℂ))) *
          ∑ ν : Fin N, c j ν * finiteResidueNeSum m a ν (j * n.natAbs / m) z
      else 0 := by rfl

/-- Contour-integral evaluation in the proof of Corollary 12 (L1103–1117): integrating
`-(m / (j n)) (w^{jn} / (ζ - z)) dζ` over `∑ ν, (c_j^ν / (2πi)) • γ_{a_ν}` yields `ratS`. -/
theorem ratS_eq_contourIntegral (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    {n : ℤ} (hn : n < 0) (hcop : Nat.Coprime n.natAbs m) (c : ℕ → Fin N → ℂ)
    {j : ℕ} (hj : 0 < j) {z : ℂ} (hz : ∀ ν : Fin N, z ≠ a ν)
    (γν : Fin N → ClosedCurve (SuperellipticSurface hm hN ha))
    (hγν : ∀ ν : Fin N, (γν ν).integral (superellipticForm hm hN ha ((j : ℤ) * n) z) =
      2 * Real.pi * Complex.I *
        (superellipticForm hm hN ha ((j : ℤ) * n) z).residue (finiteBranchPt hm hN ha ν)) :
    -((m : ℂ) / ((j : ℂ) * (n : ℂ))) *
        ComplexCycle.integral (superellipticForm hm hN ha ((j : ℤ) * n) z)
          (∑ ν : Fin N, Finsupp.single (γν ν) (c j ν / (2 * Real.pi * Complex.I))) =
      ratS m a n c j z := by
  rw [map_sum, ratS_def]
  by_cases hdvd : m ∣ j
  · simp only [hdvd, ↓reduceIte]
    have hq_pos : 0 < j * n.natAbs / m :=
      Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hj (Int.natAbs_pos.mpr hn.ne))
        (dvd_mul_of_dvd_left hdvd n.natAbs)) hm
    congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [ComplexCycle.integral_single, hγν ν, neg_mul_natAbs_eq_mul hn hdvd,
      residue_superellipticForm_finiteBranchPt_ne _ hq_pos ν (hz ν)]
    field_simp [two_pi_I_ne_zero]
  · simp only [hdvd, ↓reduceIte]
    have hsum0 : ∑ ν : Fin N, ComplexCycle.integral (superellipticForm hm hN ha ((j : ℤ) * n) z)
        (Finsupp.single (γν ν) (c j ν / (2 * Real.pi * Complex.I))) = 0 :=
      Finset.sum_eq_zero fun ν _ ↦ by
        rw [ComplexCycle.integral_single, hγν ν, neg_mul_natAbs_eq hn j,
          residue_superellipticForm_finiteBranchPt_of_not_dvd (j * n.natAbs) ν z
            (mt (dvd_mul_natAbs_iff hcop).mp hdvd), mul_zero, mul_zero]
    rw [hsum0, mul_zero]

/-- **Corollary 12 (`\label{cor_rat2}`)**: `Φ(z) = M(z) D(z)` with `M` built from `ratS` is a
fundamental solution to the Fuchsian system with rational Schlesinger matrices
`ratSchlesingerMatrix` (for all `p : ℕ`). -/
theorem isFundamentalFuchsianSolution_ratS (hm : 0 < m) (hN : 0 < N)
    (ha : Function.Injective a) {n : ℤ} (hn : n < 0) (hcop : Nat.Coprime n.natAbs m)
    (p : ℕ) (θ : Fin N → ℂ) (c : ℕ → Fin N → ℂ) (U : Set ℂ) (L : Fin N → ℂ → ℂ)
    (hU_ne : ∀ z ∈ U, ∀ i : Fin N, z ≠ a i)
    (hL_deriv : ∀ i : Fin N, ∀ z ∈ U, HasDerivAt (L i) (z - a i)⁻¹ z) :
    IsFundamentalFuchsianSolution a (ratSchlesingerMatrix m p θ n c a) U
      (fun z ↦ upperTriangularM p (fun j ↦ ratS m a n c j z) * diagonalD L θ n m p z) := by
  refine isFundamentalFuchsianSolution_of_local_cycles hm hN ha hn.ne θ U L hU_ne hL_deriv _ _
    (fun i k l hlk ↦ ratSchlesingerMatrix_apply_of_lt m p θ n c a i hlk)
    (fun i k ↦ ratSchlesingerMatrix_apply_diag m p θ n c a i rfl) ?_
  intro z₀ hz₀ d hd
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hU_nonempty : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let r_min : ℝ := Finset.univ.inf' hU_nonempty fun ν : Fin N ↦ ‖z₀ - a ν‖
  have hr_pos : 0 < r_min := (Finset.lt_inf'_iff hU_nonempty).mpr fun ν _ ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hU_ne z₀ hz₀ ν))
  let δ : ℝ := min (finiteRadius ha) (r_min / 2)
  have hδ_pos : 0 < δ := lt_min (finiteRadius_pos ha) (half_pos hr_pos)
  have hex : ∀ ν : Fin N, ∃ γ₀ : ClosedCurve (SuperellipticSurface hm hN ha),
      γ₀.trace ⊆ Set.range (affineIncl hm hN ha) ∧ (∀ P ∈ γ₀.trace, ‖zeta P - a ν‖ < δ) ∧
      ∀ (k : ℤ) {w : ℂ}, (w = a ν ∨ δ ≤ ‖w - a ν‖) →
        γ₀.integral (superellipticForm hm hN ha k w) =
          2 * Real.pi * Complex.I *
            (superellipticForm hm hN ha k w).residue (finiteBranchPt hm hN ha ν) := fun ν ↦
    exists_smallCircle_finiteBranchPt hm hN ha ν hδ_pos
  choose γν htr hlt hint using hex
  let Γ : ComplexCycle (SuperellipticSurface hm hN ha) :=
    ∑ ν : Fin N, Finsupp.single (γν ν) (c d ν / (2 * Real.pi * Complex.I))
  refine ⟨Γ, r_min / 2, half_pos hr_pos,
    (isAffineCycle_iff Γ).mpr ((ComplexCycle.trace_sum_subset Finset.univ _).trans
      (Set.iUnion₂_subset fun ν _ ↦ (ComplexCycle.trace_single_subset (γν ν) _).trans (htr ν))),
    fun w hw ↦ ?_, fun i k l hkl hsub ↦ ?_⟩
  · have hw_dist : ∀ ν : Fin N, δ ≤ ‖w - a ν‖ := fun ν ↦ by
      have h1 : ‖w - z₀‖ < r_min / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have h2 : r_min ≤ ‖z₀ - a ν‖ :=
        Finset.inf'_le (fun μ : Fin N ↦ ‖z₀ - a μ‖) (Finset.mem_univ ν)
      have htri : ‖z₀ - a ν‖ ≤ ‖w - z₀‖ + ‖w - a ν‖ := by
        rw [show z₀ - a ν = (w - a ν) - (w - z₀) by ring]
        linarith [norm_sub_le (w - a ν) (w - z₀)]
      exact (min_le_right _ _).trans (by linarith)
    have hw_ne : ∀ ν : Fin N, w ≠ a ν := fun ν hwa ↦ by
      have := hw_dist ν; rw [hwa, sub_self, norm_zero] at this; linarith
    refine ⟨?_, (ratS_eq_contourIntegral hm hN ha hn hcop c hd_pos hw_ne γν
      fun ν ↦ hint ν _ (Or.inr (hw_dist ν))).symm⟩
    rintro ⟨P, hP, hPw⟩
    have hP_un := ComplexCycle.trace_sum_subset Finset.univ _ hP
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hP_un
    obtain ⟨ν, hPν⟩ := hP_un
    have hP_lt := hlt ν P (ComplexCycle.trace_single_subset (γν ν) _ hPν)
    rw [hPw] at hP_lt; linarith [hw_dist ν]
  · have hmat := ratSchlesingerMatrix_eq_schlesingerMatrix_of_smallCircles hm hN ha p θ hn hcop c γν
      fun ν k' i' ↦ hint ν k' (by
        rcases eq_or_ne i' ν with rfl | hiν
        · exact Or.inl rfl
        · exact Or.inr ((min_le_left _ _).trans
            (by linarith [two_mul_finiteRadius_lt ha hiν, finiteRadius_pos ha])))
    rw [congrFun (congrFun (congrFun hmat i) k) l,
      schlesingerMatrix_apply_of_gt hm hN ha p θ n _ i hkl, hsub]

/-! #### Example 13 (L1119–1149) -/

/-- First superdiagonal `S_1(z) = 0` in Example 13 (`m = 2, N = 2, n = -1`). -/
theorem example13_ratS_one (a : Fin 2 → ℂ) (c : ℕ → Fin 2 → ℂ) (z : ℂ) :
    ratS 2 a (-1) c 1 z = 0 := by
  rw [ratS_def]; simp

/-- Second superdiagonal `S_2(z) = 2 c₀ / ((z - a 1) * (a 0 - a 1))` in Example 13
(`m = 2, N = 2, n = -1, c 2 0 = 0, c 2 1 = c₀`). -/
theorem example13_ratS_two (a : Fin 2 → ℂ) (c : ℕ → Fin 2 → ℂ) (c₀ : ℂ)
    (hc0 : c 2 0 = 0) (hc1 : c 2 1 = c₀) (z : ℂ) :
    ratS 2 a (-1) c 2 z = 2 * c₀ / ((z - a 1) * (a 0 - a 1)) := by
  rw [ratS_def]
  simp only [dvd_refl, ↓reduceIte, Int.natAbs_neg, Int.natAbs_one, mul_one,
    Nat.div_self (by decide : 0 < 2), Fin.sum_univ_two, hc0, hc1, zero_mul, zero_add]
  rw [finiteResidueNeSum_def]
  have her : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  simp only [Nat.sub_self, simplexFinset_two_zero, Finset.sum_singleton, her,
    Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    pow_zero, zero_add, pow_one, Ring.choose_zero_right]
  have hprod : (z - a 1) * (a 0 - a 1) = (a 1 - z) * (a 1 - a 0) := by ring
  rw [hprod, div_eq_mul_inv (2 * c₀), mul_inv]; push_cast; ring

/-- Explicit `3 × 3` Fuchsian coefficient matrix `∑ i, (z - a i)⁻¹ • B^{(i)}` in Example 13
(L1138–1145). -/
theorem example13_fuchsianCoeff (a : Fin 2 → ℂ) (ha : a 0 ≠ a 1) (θ : Fin 2 → ℂ)
    (c : ℕ → Fin 2 → ℂ) (c₀ : ℂ) (hc0 : c 2 0 = 0) (hc1 : c 2 1 = c₀) (z : ℂ) :
    (∑ i : Fin 2, (z - a i)⁻¹ • ratSchlesingerMatrix 2 3 θ (-1) c a i) =
      !![θ 0 / (z - a 0) + θ 1 / (z - a 1), 0,
           2 * c₀ / (a 0 - a 1) ^ 2 * ((z - a 0)⁻¹ - (z - a 1)⁻¹);
         0, (θ 0 + 1 / 2) / (z - a 0) + (θ 1 + 1 / 2) / (z - a 1), 0;
         0, 0, (θ 0 + 1) / (z - a 0) + (θ 1 + 1) / (z - a 1)] := by
  have her : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hsq : (a 1 - a 0) ^ 2 = (a 0 - a 1) ^ 2 := by ring
  have hB0_02 : ratSchlesingerMatrix 2 3 θ (-1) c a 0 0 2 = 2 * c₀ / (a 0 - a 1) ^ 2 := by
    rw [ratSchlesingerMatrix_apply_of_gt 2 3 θ (-1) c a 0 (by decide : (0 : Fin 3) < 2)]
    simp only [Fin.val_two, Fin.val_zero, Nat.sub_zero, dvd_refl, ↓reduceIte, Int.natAbs_neg,
      Int.natAbs_one, mul_one, Nat.div_self (by decide : 0 < 2), Fin.sum_univ_two, hc0, hc1,
      zero_mul, zero_add, show (1 : Fin 2) ≠ 0 by decide]
    rw [finiteResidueNeSum_def]
    simp only [Nat.sub_self, simplexFinset_two_zero, Finset.sum_singleton, her,
      Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      pow_zero, zero_add, pow_one, Ring.choose_zero_right]
    rw [← hsq]; field_simp [sub_ne_zero.mpr ha.symm]; ring
  have hB1_02 : ratSchlesingerMatrix 2 3 θ (-1) c a 1 0 2 = -(2 * c₀ / (a 0 - a 1) ^ 2) := by
    rw [ratSchlesingerMatrix_apply_of_gt 2 3 θ (-1) c a 1 (by decide : (0 : Fin 3) < 2)]
    simp only [Fin.val_two, Fin.val_zero, Nat.sub_zero, dvd_refl, ↓reduceIte, Int.natAbs_neg,
      Int.natAbs_one, mul_one, Nat.div_self (by decide : 0 < 2), Fin.sum_univ_two, hc0, hc1,
      zero_mul, zero_add]
    rw [finiteResidueEqSum_def, simplexFinsetOn_erase_one_two_one, Finset.sum_singleton, her,
      Finset.prod_singleton]
    simp only [Matrix.cons_val_zero, Ring.choose_one_right, Nat.cast_one]
    field_simp [sub_ne_zero.mpr ha, sub_ne_zero.mpr ha.symm]; ring
  ext k l; rw [Matrix.sum_apply, Fin.sum_univ_two]
  fin_cases k <;> fin_cases l
  · simp [exponent_def, div_eq_inv_mul]
  · simp [ratSchlesingerMatrix_apply]
  · change (z - a 0)⁻¹ * ratSchlesingerMatrix 2 3 θ (-1) c a 0 0 2 +
        (z - a 1)⁻¹ * ratSchlesingerMatrix 2 3 θ (-1) c a 1 0 2 =
      2 * c₀ / (a 0 - a 1) ^ 2 * ((z - a 0)⁻¹ - (z - a 1)⁻¹)
    rw [hB0_02, hB1_02]; ring
  · simp
  · change (z - a 0)⁻¹ * ratSchlesingerMatrix 2 3 θ (-1) c a 0 1 1 +
        (z - a 1)⁻¹ * ratSchlesingerMatrix 2 3 θ (-1) c a 1 1 1 =
      (θ 0 + 1 / 2) / (z - a 0) + (θ 1 + 1 / 2) / (z - a 1)
    simp only [ratSchlesingerMatrix_apply_diag _ _ _ _ _ _ _ rfl, exponent_def, Fin.val_one,
      Nat.cast_one, Int.cast_neg, Int.cast_one, Nat.cast_ofNat]; ring
  · simp [ratSchlesingerMatrix_apply]
  · simp
  · simp
  · change (z - a 0)⁻¹ * ratSchlesingerMatrix 2 3 θ (-1) c a 0 2 2 +
        (z - a 1)⁻¹ * ratSchlesingerMatrix 2 3 θ (-1) c a 1 2 2 =
      (θ 0 + 1) / (z - a 0) + (θ 1 + 1) / (z - a 1)
    simp only [ratSchlesingerMatrix_apply_diag _ _ _ _ _ _ _ rfl, exponent_def, Fin.val_two,
      Nat.cast_ofNat, Int.cast_neg, Int.cast_one]; ring

/-- Explicit `3 × 3` fundamental solution `Φ(z) = M(z) D(z)` in Example 13 (L1125–1132). -/
theorem example13_fundamentalSolution (a : Fin 2 → ℂ) (L : Fin 2 → ℂ → ℂ) (θ : Fin 2 → ℂ)
    (c : ℕ → Fin 2 → ℂ) (c₀ : ℂ) (hc0 : c 2 0 = 0) (hc1 : c 2 1 = c₀) (z : ℂ)
    (hz1 : z ≠ a 1) (hL1 : Complex.exp (L 1 z) = z - a 1) :
    upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) * diagonalD L θ (-1) 2 3 z =
      !![Complex.exp (θ 0 * L 0 z) * Complex.exp (θ 1 * L 1 z), 0,
           2 * c₀ / (a 0 - a 1) * Complex.exp ((θ 0 + 1) * L 0 z) * Complex.exp (θ 1 * L 1 z);
         0, Complex.exp ((θ 0 + 1 / 2) * L 0 z) * Complex.exp ((θ 1 + 1 / 2) * L 1 z), 0;
         0, 0, Complex.exp ((θ 0 + 1) * L 0 z) * Complex.exp ((θ 1 + 1) * L 1 z)] := by
  have hD0 : diagonalD L θ (-1) 2 3 z 0 0 =
      Complex.exp (θ 0 * L 0 z) * Complex.exp (θ 1 * L 1 z) := by
    simp [exponent_def, Fin.prod_univ_two]
  have hD1 : diagonalD L θ (-1) 2 3 z 1 1 =
      Complex.exp ((θ 0 + 1 / 2) * L 0 z) * Complex.exp ((θ 1 + 1 / 2) * L 1 z) := by
    simp only [diagonalD_apply_eq, exponent_def, Fin.prod_univ_two, Fin.val_one, Nat.cast_one,
      Int.cast_neg, Int.cast_one, Nat.cast_ofNat]; congr 1 <;> (congr 1; ring)
  have hD2 : diagonalD L θ (-1) 2 3 z 2 2 =
      Complex.exp ((θ 0 + 1) * L 0 z) * Complex.exp ((θ 1 + 1) * L 1 z) := by
    simp only [diagonalD_apply_eq, exponent_def, Fin.prod_univ_two, Fin.val_two, Nat.cast_ofNat,
      Int.cast_neg, Int.cast_one]; congr 1 <;> (congr 1; ring)
  have hM02 : upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 0 2 =
      2 * c₀ / ((z - a 1) * (a 0 - a 1)) := by
    rw [upperTriangularM_apply_of_gt 3 _ (by decide : (0 : Fin 3) < 2)]
    simp only [Fin.val_two, Fin.val_zero, Nat.sub_zero, partitionWeight_two,
      example13_ratS_one, example13_ratS_two a c c₀ hc0 hc1 z]; ring
  have hM01 : upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 0 1 = 0 := by
    rw [upperTriangularM_apply_of_gt 3 _ (by decide : (0 : Fin 3) < 1)]
    simp [partitionWeight_one, example13_ratS_one]
  have hM12 : upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 1 2 = 0 := by
    rw [upperTriangularM_apply_of_gt 3 _ (by decide : (1 : Fin 3) < 2)]
    simp [partitionWeight_one, example13_ratS_one]
  have hE1 : Complex.exp ((θ 1 + 1) * L 1 z) = Complex.exp (θ 1 * L 1 z) * (z - a 1) := by
    rw [add_mul, one_mul, Complex.exp_add, hL1]
  ext k l; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases k <;> fin_cases l
  · change upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 0 0 * diagonalD L θ (-1) 2 3 z 0 0 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 0 1 * diagonalD L θ (-1) 2 3 z 1 0 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 0 2 * diagonalD L θ (-1) 2 3 z 2 0 =
      Complex.exp (θ 0 * L 0 z) * Complex.exp (θ 1 * L 1 z)
    rw [diagonalD_apply_ne _ _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 0),
      diagonalD_apply_ne _ _ _ _ _ _ (by decide : (2 : Fin 3) ≠ 0),
      upperTriangularM_apply_diag 3 _ (k := 0) (l := 0) rfl, hD0]; ring
  · change upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 0 0 * diagonalD L θ (-1) 2 3 z 0 1 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 0 1 * diagonalD L θ (-1) 2 3 z 1 1 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 0 2 * diagonalD L θ (-1) 2 3 z 2 1 = 0
    rw [hM01, diagonalD_apply_ne _ _ _ _ _ _ (by decide : (0 : Fin 3) ≠ 1),
      diagonalD_apply_ne _ _ _ _ _ _ (by decide : (2 : Fin 3) ≠ 1)]; ring
  · change upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 0 0 * diagonalD L θ (-1) 2 3 z 0 2 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 0 1 * diagonalD L θ (-1) 2 3 z 1 2 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 0 2 * diagonalD L θ (-1) 2 3 z 2 2 =
      2 * c₀ / (a 0 - a 1) * Complex.exp ((θ 0 + 1) * L 0 z) * Complex.exp (θ 1 * L 1 z)
    rw [diagonalD_apply_ne _ _ _ _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      diagonalD_apply_ne _ _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 2), hM02, hD2, hE1]
    field_simp [sub_ne_zero.mpr hz1]; ring
  · simp
  · change upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 1 0 * diagonalD L θ (-1) 2 3 z 0 1 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 1 1 * diagonalD L θ (-1) 2 3 z 1 1 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 1 2 * diagonalD L θ (-1) 2 3 z 2 1 =
      Complex.exp ((θ 0 + 1 / 2) * L 0 z) * Complex.exp ((θ 1 + 1 / 2) * L 1 z)
    rw [diagonalD_apply_ne _ _ _ _ _ _ (by decide : (0 : Fin 3) ≠ 1),
      diagonalD_apply_ne _ _ _ _ _ _ (by decide : (2 : Fin 3) ≠ 1),
      upperTriangularM_apply_diag 3 _ (k := 1) (l := 1) rfl, hD1]; ring
  · change upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 1 0 * diagonalD L θ (-1) 2 3 z 0 2 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 1 1 * diagonalD L θ (-1) 2 3 z 1 2 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 1 2 * diagonalD L θ (-1) 2 3 z 2 2 = 0
    rw [hM12, diagonalD_apply_ne _ _ _ _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      diagonalD_apply_ne _ _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 2)]; ring
  · simp
  · simp
  · change upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 2 0 * diagonalD L θ (-1) 2 3 z 0 2 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 2 1 * diagonalD L θ (-1) 2 3 z 1 2 +
        upperTriangularM 3 (fun j ↦ ratS 2 a (-1) c j z) 2 2 * diagonalD L θ (-1) 2 3 z 2 2 =
      Complex.exp ((θ 0 + 1) * L 0 z) * Complex.exp ((θ 1 + 1) * L 1 z)
    rw [diagonalD_apply_ne _ _ _ _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      diagonalD_apply_ne _ _ _ _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      upperTriangularM_apply_diag 3 _ (k := 2) (l := 2) rfl, hD2]; ring

end NegativeN

end Papers.arxiv_2507_10692
