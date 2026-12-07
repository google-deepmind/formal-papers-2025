module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.Section7Refutations
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Appendix A Positive Proofs: Lemma 8 (`lem:eq1`) Parts (a) and (d)

Formalizes the positive Appendix A statements from `\section{Decomposition of the expansion}`
(`rhbridge.tex:2706–2727, 2769`) of Pierre Nicodème, *Bounded Discrete Bridges*
(`arXiv:2506.02982v3`), using standard Lean axioms only:

1. Part (a) (`eq:1uv`, `lemma_eq1_part_a_dyckProb`): on `dyckProbWalk` with the paper's
   `X`-derivative `d/dX [v₁(1 - X²)]` (matching `-v₁'(z) dz = (d/dX [v₁(1 - X²)]) dX`), all
   four functions `u₁(1 - X²)`, `v₁(1 - X²)`, `G(X)`, and `R(X)` admit convergent power series on
   `|X| < 1` with every Taylor coefficient nonzero, and hence project under `scalarSeriesProjOne`
   (`\stackrel{1}{=}`) to `1 / (1 - X)`.
2. Part (d) (`lemma_eq1_part_d`): for `X(t) = √t / √n`, `dX/dt = (1/2) (1 / (√t √n))`, which
   projects under `\stackrel{1}{=}` (`rhbridge.tex:2769`) to `1 / (√t √n)`.
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators Topology
open Finset Filter

/-- Substitution `X ↦ X^2` on `ℝ⟦X⟧`, sending `∑_{m ≥ 0} a_m Y^m` to `∑_{m ≥ 0} a_m X^{2m}`. -/
noncomputable def evenLift (F : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if Even n then F.coeff (n / 2) else 0

lemma evenLift_def (F : PowerSeries ℝ) :
    evenLift F = PowerSeries.mk fun n => if Even n then F.coeff (n / 2) else 0 := by
  unfold evenLift; rfl

private lemma evenLift_coeff_two_mul (F : PowerSeries ℝ) (m : ℕ) :
    (evenLift F).coeff (2 * m) = F.coeff m := by
  simp [evenLift, PowerSeries.coeff_mk]

private lemma evenLift_coeff_two_mul_add_one (F : PowerSeries ℝ) (m : ℕ) :
    (evenLift F).coeff (2 * m + 1) = 0 := by
  have hodd : ¬ Even (2 * m + 1) := by simp
  simp [evenLift, PowerSeries.coeff_mk, hodd]

/-- Formal geometric power series `(1 - Y)⁻¹ = ∑_{m ≥ 0} Y^m` in `ℝ⟦Y⟧`. -/
noncomputable def geomOneSubSeries : PowerSeries ℝ :=
  PowerSeries.mk fun _ => (1 : ℝ)

lemma geomOneSubSeries_def :
    geomOneSubSeries = PowerSeries.mk fun _ => (1 : ℝ) := by
  unfold geomOneSubSeries; rfl

/-- Formal binomial power series for `√(2 - Y) = √2 · (1 - Y / 2)^{1/2}` in `ℝ⟦Y⟧`. -/
noncomputable def sqrtTwoSubSeries : PowerSeries ℝ :=
  PowerSeries.mk fun m => Real.sqrt 2 * Ring.choose (1 / 2 : ℝ) m * (-1 / 2 : ℝ) ^ m

lemma sqrtTwoSubSeries_def :
    sqrtTwoSubSeries =
      PowerSeries.mk fun m => Real.sqrt 2 * Ring.choose (1 / 2 : ℝ) m * (-1 / 2 : ℝ) ^ m := by
  unfold sqrtTwoSubSeries; rfl

/-- Formal binomial power series for `(2 - Y)^{-1/2} = (√2)⁻¹ · (1 - Y / 2)^{-1/2}` in `ℝ⟦Y⟧`. -/
noncomputable def invSqrtTwoSubSeries : PowerSeries ℝ := PowerSeries.mk fun m =>
  (Real.sqrt 2)⁻¹ * Ring.choose ((1 / 2 : ℝ) + m - 1) m * (1 / 2 : ℝ) ^ m

lemma invSqrtTwoSubSeries_def :
    invSqrtTwoSubSeries = PowerSeries.mk fun m =>
      (Real.sqrt 2)⁻¹ * Ring.choose ((1 / 2 : ℝ) + m - 1) m * (1 / 2 : ℝ) ^ m := by
  unfold invSqrtTwoSubSeries; rfl

/-- Even-part series `(1 + 2 Y - Y²) / (1 - Y)²` for `dyckProbGSeries`/`dyckProbRSeries`. -/
noncomputable def dyckEvenPolySeries : PowerSeries ℝ :=
  (1 + 2 * PowerSeries.X - PowerSeries.X ^ 2) * (geomOneSubSeries * geomOneSubSeries)

lemma dyckEvenPolySeries_def :
    dyckEvenPolySeries =
      (1 + 2 * PowerSeries.X - PowerSeries.X ^ 2) * (geomOneSubSeries * geomOneSubSeries) := by
  unfold dyckEvenPolySeries; rfl

/-- Formal power series in `X` representing `u₁(1 - X²) = (1 - X √(2 - X²)) / (1 - X²)` for
`dyckProbWalk`. -/
noncomputable def dyckProbU1Series : PowerSeries ℝ :=
  evenLift geomOneSubSeries - PowerSeries.X * evenLift (sqrtTwoSubSeries * geomOneSubSeries)

lemma dyckProbU1Series_def :
    dyckProbU1Series =
      evenLift geomOneSubSeries -
        PowerSeries.X * evenLift (sqrtTwoSubSeries * geomOneSubSeries) := by
  unfold dyckProbU1Series; rfl

/-- Formal power series in `X` representing `v₁(1 - X²) = (1 + X √(2 - X²)) / (1 - X²)` for
`dyckProbWalk`. -/
noncomputable def dyckProbV1Series : PowerSeries ℝ :=
  evenLift geomOneSubSeries + PowerSeries.X * evenLift (sqrtTwoSubSeries * geomOneSubSeries)

lemma dyckProbV1Series_def :
    dyckProbV1Series =
      evenLift geomOneSubSeries +
        PowerSeries.X * evenLift (sqrtTwoSubSeries * geomOneSubSeries) := by
  unfold dyckProbV1Series; rfl

/-- Formal power series in `X` representing `G(X) = u₁(1 - X²) / v₁(1 - X²)` for
`dyckProbWalk`. -/
noncomputable def dyckProbGSeries : PowerSeries ℝ :=
  evenLift dyckEvenPolySeries -
    (2 : ℝ) • (PowerSeries.X * evenLift (sqrtTwoSubSeries * (geomOneSubSeries * geomOneSubSeries)))

lemma dyckProbGSeries_def :
    dyckProbGSeries =
      evenLift dyckEvenPolySeries - (2 : ℝ) • (PowerSeries.X *
        evenLift (sqrtTwoSubSeries * (geomOneSubSeries * geomOneSubSeries))) := by
  unfold dyckProbGSeries; rfl

/-- Formal power series in `X` representing
`R(X) = u₁(1 - X²) · (d/dX [v₁(1 - X²)]) / v₁(1 - X²)²` for `dyckProbWalk`. -/
noncomputable def dyckProbRSeries : PowerSeries ℝ :=
  (2 : ℝ) • evenLift (dyckEvenPolySeries * geomOneSubSeries * invSqrtTwoSubSeries) -
    (4 : ℝ) • (PowerSeries.X * evenLift (geomOneSubSeries * geomOneSubSeries * geomOneSubSeries))

lemma dyckProbRSeries_def :
    dyckProbRSeries =
      (2 : ℝ) • evenLift (dyckEvenPolySeries * geomOneSubSeries * invSqrtTwoSubSeries) -
        (4 : ℝ) • (PowerSeries.X *
          evenLift (geomOneSubSeries * geomOneSubSeries * geomOneSubSeries)) := by
  unfold dyckProbRSeries; rfl

private lemma powerSeries_eval_add {A B : PowerSeries ℝ} {X a b : ℝ}
    (ha : HasSum (fun n => A.coeff n * X ^ n) a)
    (hb : HasSum (fun n => B.coeff n * X ^ n) b) :
    HasSum (fun n => (A + B).coeff n * X ^ n) (a + b) := by
  simpa [map_add, add_mul] using ha.add hb

private lemma powerSeries_eval_sub {A B : PowerSeries ℝ} {X a b : ℝ}
    (ha : HasSum (fun n => A.coeff n * X ^ n) a)
    (hb : HasSum (fun n => B.coeff n * X ^ n) b) :
    HasSum (fun n => (A - B).coeff n * X ^ n) (a - b) := by
  simpa [map_sub, sub_mul] using ha.sub hb

private lemma powerSeries_eval_smul {A : PowerSeries ℝ} {c X a : ℝ}
    (ha : HasSum (fun n => A.coeff n * X ^ n) a) :
    HasSum (fun n => (c • A).coeff n * X ^ n) (c * a) := by
  simpa [PowerSeries.coeff_smul, smul_eq_mul, mul_assoc] using ha.mul_left c

private lemma powerSeries_eval_X_mul {A : PowerSeries ℝ} {X a : ℝ}
    (ha : HasSum (fun n => A.coeff n * X ^ n) a) :
    HasSum (fun n => (PowerSeries.X * A).coeff n * X ^ n) (X * a) := by
  have h1 : HasSum (fun n => (PowerSeries.X * A).coeff (n + 1) * X ^ (n + 1)) (X * a) := by
    simpa [PowerSeries.coeff_succ_X_mul, pow_succ', mul_left_comm, mul_assoc] using ha.mul_left X
  exact (hasSum_nat_add_iff' (f := fun n => (PowerSeries.X * A).coeff n * X ^ n) 1).mp
    (by simpa using h1)

private lemma powerSeries_eval_mul {A B : PowerSeries ℝ} {X a b : ℝ}
    (ha : HasSum (fun n => A.coeff n * X ^ n) a) (hsa : Summable (fun n => ‖A.coeff n * X ^ n‖))
    (hb : HasSum (fun n => B.coeff n * X ^ n) b) (hsb : Summable (fun n => ‖B.coeff n * X ^ n‖)) :
    HasSum (fun n => (A * B).coeff n * X ^ n) (a * b) ∧
      Summable (fun n => ‖(A * B).coeff n * X ^ n‖) := by
  have hrew (n : ℕ) :
      ∑ kl ∈ Finset.antidiagonal n, (A.coeff kl.1 * X ^ kl.1) * (B.coeff kl.2 * X ^ kl.2) =
        (A * B).coeff n * X ^ n := by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  have hsum : Summable (fun n : ℕ => (A * B).coeff n * X ^ n) :=
    (summable_sum_mul_antidiagonal_of_summable_norm' hsa ha.summable hsb hb.summable).congr hrew
  have hnorm : Summable (fun n : ℕ => ‖(A * B).coeff n * X ^ n‖) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hsa hsb).congr fun n => by rw [hrew n]
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa hsb
  simp_rw [hrew, ha.tsum_eq, hb.tsum_eq] at htsum
  exact ⟨htsum ▸ hsum.hasSum, hnorm⟩

private lemma powerSeries_eval_evenLift {F : PowerSeries ℝ} {X a : ℝ}
    (ha : HasSum (fun m => F.coeff m * (X ^ 2) ^ m) a) :
    HasSum (fun n => (evenLift F).coeff n * X ^ n) a := by
  let idx : ℕ → ℕ := fun m => 2 * m
  have hinj : Function.Injective idx := fun a b h => by dsimp [idx] at h; omega
  have hcomp : HasSum ((fun n => (evenLift F).coeff n * X ^ n) ∘ idx) a := by
    refine ha.congr fun m => ?_
    simp only [Function.comp_apply, idx, evenLift_coeff_two_mul, pow_mul]
  refine (hinj.hasSum_iff ?_).mp hcomp
  intro n hn
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact absurd ⟨m, show idx m = m + m by dsimp [idx]; omega⟩ hn
  · simp [evenLift_coeff_two_mul_add_one]

private lemma geomOneSubSeries_eval {y : ℝ} (hy : |y| < 1) :
    HasSum (fun m => geomOneSubSeries.coeff m * y ^ m) ((1 - y)⁻¹) ∧
      Summable (fun m => ‖geomOneSubSeries.coeff m * y ^ m‖) := by
  have hg : HasSum (fun m : ℕ => y ^ m) ((1 - y)⁻¹) := hasSum_geometric_of_abs_lt_one hy
  have hsn : Summable (fun m : ℕ => ‖y ^ m‖) := by
    simpa [Real.norm_eq_abs, abs_pow] using summable_geometric_of_abs_lt_one hy
  refine ⟨hg.congr fun m => ?_, hsn.congr fun m => ?_⟩ <;>
    simp [geomOneSubSeries, PowerSeries.coeff_mk]

private lemma sqrtTwoSubSeries_eval {y : ℝ} (hy : |y| ≤ 1) :
    HasSum (fun m => sqrtTwoSubSeries.coeff m * y ^ m) (Real.sqrt (2 - y)) ∧
      Summable (fun m => ‖sqrtTwoSubSeries.coeff m * y ^ m‖) := by
  have hz_norm : ‖-y / 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hz_ball : (-y / 2 : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one,
      ← Real.norm_eq_abs]
    exact hz_norm
  have hfps := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))
  have hsum_b := (hfps.hasSum (by simpa using hz_ball)).mul_left (Real.sqrt 2)
  rw [zero_add] at hsum_b
  have hval : Real.sqrt 2 * (1 + (-y / 2)) ^ (1 / 2 : ℝ) = Real.sqrt (2 - y) := by
    have h1y : 0 ≤ 1 + (-y / 2) := by linarith [abs_le.mp hy]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [hval] at hsum_b
  have hterm (m : ℕ) :
      Real.sqrt 2 * binomialSeries ℝ (1 / 2 : ℝ) m (fun _ => (-y / 2 : ℝ)) =
        sqrtTwoSubSeries.coeff m * y ^ m := by
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
    simp only [sqrtTwoSubSeries, PowerSeries.coeff_mk]
    rw [show (-y / 2 : ℝ) = (-1 / 2 : ℝ) * y by ring, mul_pow]
    ring
  have hrad : (-y / 2 : ℝ) ∈ Metric.eball (0 : ℝ) (binomialSeries ℝ (1 / 2 : ℝ)).radius := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hz_norm) hfps.r_le
  have hsn_b := ((binomialSeries ℝ (1 / 2 : ℝ)).summable_norm_apply hrad).mul_left (Real.sqrt 2)
  refine ⟨hsum_b.congr fun s => Finset.sum_congr rfl fun m _ => hterm m, ?_⟩
  refine hsn_b.congr fun m => ?_
  rw [← hterm m, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]

private lemma invSqrtTwoSubSeries_eval {y : ℝ} (hy : |y| ≤ 1) :
    HasSum (fun m => invSqrtTwoSubSeries.coeff m * y ^ m) (1 / Real.sqrt (2 - y)) ∧
      Summable (fun m => ‖invSqrtTwoSubSeries.coeff m * y ^ m‖) := by
  have hz_norm : ‖y / 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hz_ball : (y / 2 : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one,
      ← Real.norm_eq_abs]
    exact hz_norm
  have hfps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)
  have hsum_b := (hfps.hasSum (by simpa using hz_ball)).mul_left ((Real.sqrt 2)⁻¹)
  rw [zero_add] at hsum_b
  have hval : (Real.sqrt 2)⁻¹ * (1 / (1 - y / 2) ^ (1 / 2 : ℝ)) = 1 / Real.sqrt (2 - y) := by
    have h1y : 0 < 1 - y / 2 := by linarith [abs_le.mp hy]
    rw [← Real.sqrt_eq_rpow, ← one_div, one_div_mul_one_div,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2; ring
  rw [hval] at hsum_b
  have hterm (m : ℕ) :
      (Real.sqrt 2)⁻¹ *
          (FormalMultilinearSeries.ofScalars ℝ
            (fun n => Ring.choose ((1 / 2 : ℝ) + n - 1) n) m (fun _ => (y / 2 : ℝ))) =
        invSqrtTwoSubSeries.coeff m * y ^ m := by
    rw [FormalMultilinearSeries.ofScalars_apply_eq]
    simp only [invSqrtTwoSubSeries, PowerSeries.coeff_mk]
    rw [show (y / 2 : ℝ) = (1 / 2 : ℝ) * y by ring, mul_pow]
    ring
  have hrad : (y / 2 : ℝ) ∈
      Metric.eball (0 : ℝ)
        (FormalMultilinearSeries.ofScalars ℝ
          (fun n => Ring.choose ((1 / 2 : ℝ) + n - 1) n)).radius := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr hz_norm) hfps.r_le
  have hsn_b :=
    ((FormalMultilinearSeries.ofScalars ℝ
      (fun n => Ring.choose ((1 / 2 : ℝ) + n - 1) n)).summable_norm_apply hrad).mul_left
      ((Real.sqrt 2)⁻¹)
  refine ⟨hsum_b.congr fun s => Finset.sum_congr rfl fun m _ => hterm m, ?_⟩
  refine hsn_b.congr fun m => ?_
  rw [← hterm m, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]

private lemma ring_choose_succ_real (a : ℝ) (n : ℕ) :
    Ring.choose a (n + 1) = Ring.choose a n * ((a - n) / (n + 1)) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
    descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    (by positivity : (n : ℝ) + 1 ≠ 0)]

private lemma sqrtTwoSubSeries_coeff_neg {m : ℕ} (hm : 1 ≤ m) :
    sqrtTwoSubSeries.coeff m < 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  have hsub : ∀ j : ℕ, Ring.choose (1 / 2 : ℝ) (j + 1) * (-1 / 2 : ℝ) ^ (j + 1) < 0 := by
    intro j
    induction j with
    | zero => rw [Ring.choose_one_right]; norm_num
    | succ j ih =>
      rw [ring_choose_succ_real, pow_succ, show Ring.choose (1 / 2 : ℝ) (j + 1) *
            (((1 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ) + 1)) *
            ((-1 / 2 : ℝ) ^ (j + 1) * (-1 / 2 : ℝ)) =
          (Ring.choose (1 / 2 : ℝ) (j + 1) * (-1 / 2 : ℝ) ^ (j + 1)) *
            (((1 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ) + 1) *
              (-1 / 2 : ℝ)) by ring]
      exact mul_neg_of_neg_of_pos ih (mul_pos_of_neg_of_neg
        (div_neg_of_neg_of_pos (by push_cast; linarith) (by positivity)) (by norm_num))
  simp only [sqrtTwoSubSeries, PowerSeries.coeff_mk, mul_assoc]
  exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) (hsub k)

private lemma sqrtTwoSubSeries_mul_geom_coeff_gt_one (k : ℕ) :
    1 < (sqrtTwoSubSeries * geomOneSubSeries).coeff k := by
  have ⟨hsum, _⟩ := sqrtTwoSubSeries_eval (y := 1) (by norm_num)
  simp only [mul_one, one_pow, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one] at hsum
  have hsplit := hsum.summable.sum_add_tsum_nat_add (k + 1)
  rw [hsum.tsum_eq] at hsplit
  have htail_summ : Summable (fun m : ℕ => -sqrtTwoSubSeries.coeff (m + (k + 1))) :=
    ((summable_nat_add_iff (k + 1)).mpr hsum.summable).neg
  have htail_le := htail_summ.le_tsum 0 fun m _ =>
    le_of_lt (neg_pos.mpr (sqrtTwoSubSeries_coeff_neg (by omega)))
  rw [tsum_neg] at htail_le
  have htail_pos : 0 < -sqrtTwoSubSeries.coeff (0 + (k + 1)) :=
    neg_pos.mpr (sqrtTwoSubSeries_coeff_neg (by omega))
  have hcoeff_eq : (sqrtTwoSubSeries * geomOneSubSeries).coeff k =
      ∑ m ∈ Finset.range (k + 1), sqrtTwoSubSeries.coeff m := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun m _ => by simp [geomOneSubSeries, PowerSeries.coeff_mk]
  rw [hcoeff_eq]; linarith

private lemma invSqrtTwoSubSeries_coeff_pos (m : ℕ) :
    0 < invSqrtTwoSubSeries.coeff m := by
  have hch : 0 < Ring.choose ((1 / 2 : ℝ) + m - 1) m := by
    rw [← Ring.multichoose_eq]
    have hmul : (m.factorial : ℝ) * Ring.multichoose (1 / 2 : ℝ) m =
        (ascPochhammer ℕ m).smeval (1 / 2 : ℝ) := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) m
    have hasc : 0 < (ascPochhammer ℕ m).smeval (1 / 2 : ℝ) := by
      rw [Polynomial.ascPochhammer_smeval_eq_eval]
      exact ascPochhammer_pos m (1 / 2 : ℝ) (by norm_num)
    have hfac : (0 : ℝ) < m.factorial := by positivity
    nlinarith
  simp only [invSqrtTwoSubSeries, PowerSeries.coeff_mk]
  positivity

private lemma geomSq_coeff (m : ℕ) :
    (geomOneSubSeries * geomOneSubSeries).coeff m = (m : ℝ) + 1 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [geomOneSubSeries, PowerSeries.coeff_mk]

private lemma dyckEvenPolySeries_coeff_pos (k : ℕ) :
    0 < dyckEvenPolySeries.coeff k := by
  rw [dyckEvenPolySeries, sub_mul, add_mul, one_mul, map_sub, map_add]
  rcases k with _ | k
  · simp [geomSq_coeff]
  · rcases k with _ | k
    · have hmid : ((2 * PowerSeries.X) * (geomOneSubSeries * geomOneSubSeries)).coeff 1 =
          2 * (geomOneSubSeries * geomOneSubSeries).coeff 0 := by
        rw [mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul]
      have hsq : (PowerSeries.X ^ 2 * (geomOneSubSeries * geomOneSubSeries)).coeff 1 = 0 := by
        rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
        simp
      rw [geomSq_coeff, hmid, hsq, geomSq_coeff]
      norm_num
    · have hmid : ((2 * PowerSeries.X) * (geomOneSubSeries * geomOneSubSeries)).coeff (k + 2) =
          2 * (((k + 1 : ℕ) : ℝ) + 1) := by
        rw [mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul, geomSq_coeff]
      have hsq : (PowerSeries.X ^ 2 * (geomOneSubSeries * geomOneSubSeries)).coeff (k + 2) =
          (k : ℝ) + 1 := by
        rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          geomSq_coeff]
      rw [geomSq_coeff, hmid, hsq]
      push_cast; linarith

private lemma pos_coeffs_mul {A B : PowerSeries ℝ} (hA : ∀ m, 0 < A.coeff m)
    (hB : ∀ m, 0 < B.coeff m) (k : ℕ) : 0 < (A * B).coeff k := by
  rw [PowerSeries.coeff_mul]
  have hmem : (0, k) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (zero_add k)
  have h0k : 0 < A.coeff 0 * B.coeff k := mul_pos (hA 0) (hB k)
  have hle : A.coeff 0 * B.coeff k ≤
      ∑ p ∈ Finset.antidiagonal k, A.coeff p.1 * B.coeff p.2 :=
    Finset.single_le_sum (fun p _ => mul_nonneg (hA p.1).le (hB p.2).le) hmem
  linarith

/-- Positive formalization of Lemma 8(a) (`lem:eq1`, `eq:1uv`, `rhbridge.tex:2706–2714, 2727`)
on `dyckProbWalk` (`P(1) = 1, P'(1) = 0, σ = 1`): along `z = 1 - X^2`, `u₁(z), v₁(z)` solve the
kernel equation `1 - z P(u) = 0`, `v₁'(X) = d/dX [v₁(1 - X²)]` is the `X`-derivative of
`X ↦ v₁(1 - X²)` (matching `-v₁'(z) dz = (d/dX [v₁(1 - X²)]) dX`), all four functions
`u₁(1 - X²)`, `v₁(1 - X²)`, `G(X) = u₁(1 - X²) / v₁(1 - X²)`, and
`R(X) = u₁(1 - X²) · (d/dX [v₁(1 - X²)]) / v₁(1 - X²)²` admit convergent power series at
`X = 0` (`|X| < 1`) with every Taylor coefficient nonzero, and hence their scalar-support
projections (`\stackrel{1}{=}`) all equal the geometric series `1 / (1 - X)`. -/
theorem lemma_eq1_part_a_dyckProb :
    let u₁ : ℝ → ℝ := fun z => (1 - Real.sqrt (1 - z ^ 2)) / z
    let v₁ : ℝ → ℝ := fun z => (1 + Real.sqrt (1 - z ^ 2)) / z
    let v₁XDeriv : ℝ → ℝ :=
      fun X => 2 * (1 + X * Real.sqrt (2 - X ^ 2)) / ((1 - X ^ 2) ^ 2 * Real.sqrt (2 - X ^ 2))
    let G : ℝ → ℝ := fun X => u₁ (1 - X ^ 2) / v₁ (1 - X ^ 2)
    let R : ℝ → ℝ := fun X => u₁ (1 - X ^ 2) * v₁XDeriv X / (v₁ (1 - X ^ 2)) ^ 2
    (dyckProbWalk.IsLukasiewicz ∧ dyckProbWalk.IsProbabilityWalk ∧
      dyckProbWalk.derivPReal 1 = 0 ∧ dyckProbWalk.deriv2PReal 1 = 1) ∧
    (∀ z ∈ Set.Ioo (0 : ℝ) 1,
      0 < u₁ z ∧ u₁ z < 1 ∧ 1 < v₁ z ∧
      1 - z * dyckProbWalk.evalPReal (u₁ z) = 0 ∧
      1 - z * dyckProbWalk.evalPReal (v₁ z) = 0) ∧
    (∀ X ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun Y => v₁ (1 - Y ^ 2)) (v₁XDeriv X) X ∧
      HasSum (fun n => dyckProbU1Series.coeff n * X ^ n) (u₁ (1 - X ^ 2)) ∧
      HasSum (fun n => dyckProbV1Series.coeff n * X ^ n) (v₁ (1 - X ^ 2)) ∧
      HasSum (fun n => dyckProbGSeries.coeff n * X ^ n) (G X) ∧
      HasSum (fun n => dyckProbRSeries.coeff n * X ^ n) (R X)) ∧
    (∀ n : ℕ,
      dyckProbU1Series.coeff n ≠ 0 ∧ dyckProbV1Series.coeff n ≠ 0 ∧
      dyckProbGSeries.coeff n ≠ 0 ∧ dyckProbRSeries.coeff n ≠ 0) ∧
    (scalarSeriesProjOne dyckProbU1Series = PowerSeries.mk (fun _ => (1 : ℝ)) ∧
      scalarSeriesProjOne dyckProbV1Series = PowerSeries.mk (fun _ => (1 : ℝ)) ∧
      scalarSeriesProjOne dyckProbGSeries = PowerSeries.mk (fun _ => (1 : ℝ)) ∧
      scalarSeriesProjOne dyckProbRSeries = PowerSeries.mk (fun _ => (1 : ℝ)) ∧
      (1 - PowerSeries.X : PowerSeries ℝ) * scalarSeriesProjOne dyckProbU1Series = 1 ∧
      (1 - PowerSeries.X : PowerSeries ℝ) * scalarSeriesProjOne dyckProbV1Series = 1 ∧
      (1 - PowerSeries.X : PowerSeries ℝ) * scalarSeriesProjOne dyckProbGSeries = 1 ∧
      (1 - PowerSeries.X : PowerSeries ℝ) * scalarSeriesProjOne dyckProbRSeries = 1) := by
  intro u₁ v₁ v₁XDeriv G R
  have ⟨_, _, _, hprob, hd1, hd2⟩ := dyckProbWalk_standing_hypotheses
  have hstanding : dyckProbWalk.IsLukasiewicz ∧ dyckProbWalk.IsProbabilityWalk ∧
      dyckProbWalk.derivPReal 1 = 0 ∧ dyckProbWalk.deriv2PReal 1 = 1 :=
    ⟨by rw [dyckProbWalk.isLukasiewicz_iff]; exact dyckProbWalk_data_aux.1, hprob, hd1, hd2⟩
  have hroots : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      0 < u₁ z ∧ u₁ z < 1 ∧ 1 < v₁ z ∧
      1 - z * dyckProbWalk.evalPReal (u₁ z) = 0 ∧
      1 - z * dyckProbWalk.evalPReal (v₁ z) = 0 := by
    intro z hz
    have hz0 : 0 < z := hz.1
    have hz1 : z < 1 := hz.2
    have h1z2_pos : 0 < 1 - z ^ 2 := sub_pos.mpr (by nlinarith)
    have h1z2_lt : 1 - z ^ 2 < 1 := by nlinarith [sq_pos_of_pos hz0]
    have hs_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr h1z2_pos
    have hs_sq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z2_pos.le
    have hs_lt_1 : Real.sqrt (1 - z ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; simpa using h1z2_lt
    have hs_gt_sub : 1 - z < Real.sqrt (1 - z ^ 2) := by
      have hsq : (1 - z) ^ 2 < 1 - z ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 - z - Real.sqrt (1 - z ^ 2)), hs_sq]
    have hu_pos : 0 < u₁ z := div_pos (sub_pos.mpr hs_lt_1) hz0
    have hu_lt : u₁ z < 1 := (div_lt_one hz0).mpr (by linarith)
    have huv : u₁ z * v₁ z = 1 := by
      dsimp [u₁, v₁]
      field_simp [hz0.ne']
      nlinarith [hs_sq]
    have hv_gt : 1 < v₁ z :=
      lt_of_mul_lt_mul_left (show u₁ z * 1 < u₁ z * v₁ z by linarith) hu_pos.le
    have hu_inv : (u₁ z)⁻¹ = v₁ z := inv_eq_of_mul_eq_one_right huv
    have hv_inv : (v₁ z)⁻¹ = u₁ z := inv_eq_of_mul_eq_one_left huv
    have hk_u : 1 - z * dyckProbWalk.evalPReal (u₁ z) = 0 := by
      rw [dyckProbWalk_evalPReal_eq, hu_inv]
      dsimp [u₁, v₁]
      field_simp [hz0.ne']
      ring
    have hk_v : 1 - z * dyckProbWalk.evalPReal (v₁ z) = 0 := by
      rw [dyckProbWalk_evalPReal_eq, hv_inv]
      dsimp [u₁, v₁]
      field_simp [hz0.ne']
      ring
    exact ⟨hu_pos, hu_lt, hv_gt, hk_u, hk_v⟩
  have hseries : ∀ X ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun Y => v₁ (1 - Y ^ 2)) (v₁XDeriv X) X ∧
      HasSum (fun n => dyckProbU1Series.coeff n * X ^ n) (u₁ (1 - X ^ 2)) ∧
      HasSum (fun n => dyckProbV1Series.coeff n * X ^ n) (v₁ (1 - X ^ 2)) ∧
      HasSum (fun n => dyckProbGSeries.coeff n * X ^ n) (G X) ∧
      HasSum (fun n => dyckProbRSeries.coeff n * X ^ n) (R X) := by
    intro X hX
    have hX0 : 0 < X := hX.1
    have hX1 : X < 1 := hX.2
    have hy_lt : |X ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg X)]
      nlinarith
    have hy_le : |X ^ 2| ≤ 1 := hy_lt.le
    have h1mX2 : 0 < 1 - X ^ 2 := sub_pos.mpr (by nlinarith)
    have h2mX2 : 0 < 2 - X ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (2 - X ^ 2) := Real.sqrt_pos.mpr h2mX2
    have hsq_eq : Real.sqrt (1 - (1 - X ^ 2) ^ 2) = X * Real.sqrt (2 - X ^ 2) := by
      rw [show 1 - (1 - X ^ 2) ^ 2 = X ^ 2 * (2 - X ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX0.le]
    have hsq_deriv : HasDerivAt (fun Y => v₁ (1 - Y ^ 2)) (v₁XDeriv X) X := by
      have hz_mem : 1 - X ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨h1mX2, by nlinarith [sq_pos_of_pos hX0]⟩
      have h1z2_pos : 0 < 1 - (1 - X ^ 2) ^ 2 := sub_pos.mpr (by nlinarith [hz_mem.1, hz_mem.2])
      have hv_z : HasDerivAt v₁
          (-(1 + Real.sqrt (1 - (1 - X ^ 2) ^ 2)) /
            ((1 - X ^ 2) ^ 2 * Real.sqrt (1 - (1 - X ^ 2) ^ 2))) (1 - X ^ 2) := by
        have hinner : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (-(2 * (1 - X ^ 2))) (1 - X ^ 2) := by
          simpa using ((hasDerivAt_pow 2 (1 - X ^ 2)).const_sub (1 : ℝ)).congr_deriv (by ring)
        have hsq_d : HasDerivAt (fun w : ℝ => Real.sqrt (1 - w ^ 2))
            (-(2 * (1 - X ^ 2)) / (2 * Real.sqrt (1 - (1 - X ^ 2) ^ 2))) (1 - X ^ 2) :=
          hinner.sqrt h1z2_pos.ne'
        have hnum := hsq_d.const_add 1
        have hdiv := hnum.div (hasDerivAt_id' (1 - X ^ 2)) h1mX2.ne'
        refine hdiv.congr_deriv ?_
        have hs_sq := Real.sq_sqrt h1z2_pos.le
        field_simp [h1mX2.ne', Real.sqrt_pos.mpr h1z2_pos |>.ne']
        nlinarith [hs_sq]
      have hz_X : HasDerivAt (fun Y : ℝ => 1 - Y ^ 2) (-(2 * X)) X := by
        simpa using ((hasDerivAt_pow 2 X).const_sub (1 : ℝ)).congr_deriv (by ring)
      refine (hv_z.comp X hz_X).congr_deriv ?_
      rw [hsq_eq]
      dsimp [v₁XDeriv]
      field_simp [h1mX2.ne', hX0.ne', hsq_pos.ne']
    have ⟨hgeom, hgeom_sn⟩ := geomOneSubSeries_eval hy_lt
    have ⟨hsqrt, hsqrt_sn⟩ := sqrtTwoSubSeries_eval hy_le
    have ⟨hinvsqrt, hinvsqrt_sn⟩ := invSqrtTwoSubSeries_eval hy_le
    have ⟨hsqrt_geom, _⟩ := powerSeries_eval_mul hsqrt hsqrt_sn hgeom hgeom_sn
    have ⟨hgeom2, hgeom2_sn⟩ := powerSeries_eval_mul hgeom hgeom_sn hgeom hgeom_sn
    have ⟨hgeom3, _⟩ := powerSeries_eval_mul hgeom2 hgeom2_sn hgeom hgeom_sn
    have ⟨hsqrt_geom2, _⟩ := powerSeries_eval_mul hsqrt hsqrt_sn hgeom2 hgeom2_sn
    have hpoly : HasSum
          (fun m => ((1 + 2 * PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℝ).coeff m) *
            (X ^ 2) ^ m) (1 + 2 * X ^ 2 - X ^ 4) ∧
        Summable
          (fun m => ‖((1 + 2 * PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℝ).coeff m) *
            (X ^ 2) ^ m‖) := by
      have h1 : HasSum (fun m : ℕ => (1 : PowerSeries ℝ).coeff m * (X ^ 2) ^ m) 1 := by
        refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr fun s => Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m = 0 <;> simp [hm, PowerSeries.coeff_one]
      have hx := powerSeries_eval_X_mul h1
      have hx2 : HasSum (fun m : ℕ => (PowerSeries.X ^ 2 : PowerSeries ℝ).coeff m * (X ^ 2) ^ m)
          (X ^ 4) := by
        have hx2' := powerSeries_eval_X_mul hx
        rw [show X ^ 2 * (X ^ 2 * 1) = X ^ 4 by ring] at hx2'
        refine hx2'.congr fun s => Finset.sum_congr rfl fun m _ => ?_
        simp only [pow_two, mul_one]
      have h2x : HasSum (fun m : ℕ => (2 * PowerSeries.X : PowerSeries ℝ).coeff m * (X ^ 2) ^ m)
          (2 * X ^ 2) := by
        have h2x' := powerSeries_eval_smul (c := (2 : ℝ)) hx
        rw [show (2 : ℝ) * (X ^ 2 * 1) = 2 * X ^ 2 by ring] at h2x'
        refine h2x'.congr fun s => Finset.sum_congr rfl fun m _ => ?_
        dsimp only; rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_smul, smul_eq_mul, mul_one]
      refine ⟨powerSeries_eval_sub (powerSeries_eval_add h1 h2x) hx2,
        summable_of_ne_finset_zero (s := Finset.range 3) fun m hm => ?_⟩
      have hm3 : 3 ≤ m := by simpa [Finset.mem_range] using hm
      have h0 : (1 : PowerSeries ℝ).coeff m = 0 := by
        rw [PowerSeries.coeff_one]; split_ifs with h <;> [omega; rfl]
      have h1' : (2 * PowerSeries.X : PowerSeries ℝ).coeff m = 0 := by
        rw [← map_ofNat (PowerSeries.C : ℝ →+* PowerSeries ℝ) 2, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X]
        split_ifs with h <;> [omega; simp]
      have h2' : (PowerSeries.X ^ 2 : PowerSeries ℝ).coeff m = 0 := by
        rw [PowerSeries.coeff_X_pow]; split_ifs with h <;> [omega; rfl]
      simp [map_sub, map_add, h0, h1', h2']
    have ⟨hdyck_even, hdyck_even_sn⟩ :=
      powerSeries_eval_mul hpoly.1 hpoly.2 hgeom2 hgeom2_sn
    have ⟨hdyck_even_g, hdyck_even_g_sn⟩ :=
      powerSeries_eval_mul hdyck_even hdyck_even_sn hgeom hgeom_sn
    have ⟨hdyck_even_r, _⟩ :=
      powerSeries_eval_mul hdyck_even_g hdyck_even_g_sn hinvsqrt hinvsqrt_sn
    have hu_sum : HasSum (fun n => dyckProbU1Series.coeff n * X ^ n) (u₁ (1 - X ^ 2)) := by
      rw [dyckProbU1Series_def]
      have hval : (1 - X ^ 2)⁻¹ - X * (Real.sqrt (2 - X ^ 2) * (1 - X ^ 2)⁻¹) =
          u₁ (1 - X ^ 2) := by
        dsimp [u₁]; rw [hsq_eq]; field_simp [h1mX2.ne']
      rw [← hval]
      exact powerSeries_eval_sub (powerSeries_eval_evenLift hgeom)
        (powerSeries_eval_X_mul (powerSeries_eval_evenLift hsqrt_geom))
    have hv_sum : HasSum (fun n => dyckProbV1Series.coeff n * X ^ n) (v₁ (1 - X ^ 2)) := by
      rw [dyckProbV1Series_def]
      have hval : (1 - X ^ 2)⁻¹ + X * (Real.sqrt (2 - X ^ 2) * (1 - X ^ 2)⁻¹) =
          v₁ (1 - X ^ 2) := by
        dsimp [v₁]; rw [hsq_eq]; field_simp [h1mX2.ne']
      rw [← hval]
      exact powerSeries_eval_add (powerSeries_eval_evenLift hgeom)
        (powerSeries_eval_X_mul (powerSeries_eval_evenLift hsqrt_geom))
    have hg_sum : HasSum (fun n => dyckProbGSeries.coeff n * X ^ n) (G X) := by
      rw [dyckProbGSeries_def]
      have hval : (1 + 2 * X ^ 2 - X ^ 4) * ((1 - X ^ 2)⁻¹ * (1 - X ^ 2)⁻¹) -
          2 * (X * (Real.sqrt (2 - X ^ 2) * ((1 - X ^ 2)⁻¹ * (1 - X ^ 2)⁻¹))) = G X := by
        dsimp [G]
        rw [dyckProbWalk_ratio_eq hX0 hX1]
        have hsq2 : Real.sqrt (2 - X ^ 2) ^ 2 = 2 - X ^ 2 := Real.sq_sqrt h2mX2.le
        have hden : 1 + X * Real.sqrt (2 - X ^ 2) ≠ 0 := by positivity
        field_simp [h1mX2.ne', hden]
        nlinarith [hsq2]
      rw [← hval]
      exact powerSeries_eval_sub (powerSeries_eval_evenLift hdyck_even)
        (powerSeries_eval_smul (powerSeries_eval_X_mul (powerSeries_eval_evenLift hsqrt_geom2)))
    have hr_sum : HasSum (fun n => dyckProbRSeries.coeff n * X ^ n) (R X) := by
      rw [dyckProbRSeries_def]
      have hval : 2 * ((1 + 2 * X ^ 2 - X ^ 4) * ((1 - X ^ 2)⁻¹ * (1 - X ^ 2)⁻¹) *
            (1 - X ^ 2)⁻¹ * (1 / Real.sqrt (2 - X ^ 2))) -
          4 * (X * ((1 - X ^ 2)⁻¹ * (1 - X ^ 2)⁻¹ * (1 - X ^ 2)⁻¹)) = R X := by
        dsimp [R, u₁, v₁, v₁XDeriv]
        rw [hsq_eq]
        have hsq2 : Real.sqrt (2 - X ^ 2) ^ 2 = 2 - X ^ 2 := Real.sq_sqrt h2mX2.le
        have hden : 1 + X * Real.sqrt (2 - X ^ 2) ≠ 0 := by positivity
        field_simp [h1mX2.ne', hsq_pos.ne', hden]
        nlinarith [hsq2]
      rw [← hval]
      exact powerSeries_eval_sub
        (powerSeries_eval_smul (powerSeries_eval_evenLift hdyck_even_r))
        (powerSeries_eval_smul (powerSeries_eval_X_mul (powerSeries_eval_evenLift hgeom3)))
    exact ⟨hsq_deriv, hu_sum, hv_sum, hg_sum, hr_sum⟩
  have hx_even (F : PowerSeries ℝ) (k : ℕ) : (PowerSeries.X * evenLift F).coeff (2 * k) = 0 := by
    rcases k with _ | k
    · simp
    · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
        evenLift_coeff_two_mul_add_one]
  have hx_odd (F : PowerSeries ℝ) (k : ℕ) :
      (PowerSeries.X * evenLift F).coeff (2 * k + 1) = F.coeff k := by
    rw [PowerSeries.coeff_succ_X_mul, evenLift_coeff_two_mul]
  have hgeom_pos : ∀ m : ℕ, 0 < geomOneSubSeries.coeff m := fun m => by
    simp [geomOneSubSeries, PowerSeries.coeff_mk]
  have hsqrt_geom2_pos : ∀ k : ℕ,
      1 < (sqrtTwoSubSeries * (geomOneSubSeries * geomOneSubSeries)).coeff k := by
    intro k
    rw [← mul_assoc, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hge : ∑ m ∈ Finset.range (k + 1), (1 : ℝ) <
        ∑ m ∈ Finset.range (k + 1),
          (sqrtTwoSubSeries * geomOneSubSeries).coeff m * geomOneSubSeries.coeff (k - m) := by
      refine Finset.sum_lt_sum (fun m _ => ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), ?_⟩
      · simp only [geomOneSubSeries, PowerSeries.coeff_mk, mul_one]
        exact (sqrtTwoSubSeries_mul_geom_coeff_gt_one m).le
      · simp only [geomOneSubSeries, PowerSeries.coeff_mk, mul_one]
        exact sqrtTwoSubSeries_mul_geom_coeff_gt_one 0
    have hsum1 : ∑ _m ∈ Finset.range (k + 1), (1 : ℝ) = (k : ℝ) + 1 := by simp
    rw [hsum1] at hge
    linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hnonzero : ∀ n : ℕ,
      dyckProbU1Series.coeff n ≠ 0 ∧ dyckProbV1Series.coeff n ≠ 0 ∧
      dyckProbGSeries.coeff n ≠ 0 ∧ dyckProbRSeries.coeff n ≠ 0 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring]
      have hu : dyckProbU1Series.coeff (2 * k) = 1 := by
        rw [dyckProbU1Series_def, map_sub, evenLift_coeff_two_mul, hx_even, sub_zero]
        simp [geomOneSubSeries, PowerSeries.coeff_mk]
      have hv : dyckProbV1Series.coeff (2 * k) = 1 := by
        rw [dyckProbV1Series_def, map_add, evenLift_coeff_two_mul, hx_even, add_zero]
        simp [geomOneSubSeries, PowerSeries.coeff_mk]
      have hg : 0 < dyckProbGSeries.coeff (2 * k) := by
        rw [dyckProbGSeries_def, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
          evenLift_coeff_two_mul, hx_even, mul_zero, sub_zero]
        exact dyckEvenPolySeries_coeff_pos k
      have hr : 0 < dyckProbRSeries.coeff (2 * k) := by
        rw [dyckProbRSeries_def, map_sub, PowerSeries.coeff_smul,
          PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, evenLift_coeff_two_mul, hx_even,
          mul_zero, sub_zero]
        exact mul_pos (by norm_num)
          (pos_coeffs_mul (pos_coeffs_mul dyckEvenPolySeries_coeff_pos hgeom_pos)
            invSqrtTwoSubSeries_coeff_pos k)
      exact ⟨by linarith, by linarith, hg.ne', hr.ne'⟩
    · have hu : dyckProbU1Series.coeff (2 * k + 1) < -1 := by
        rw [dyckProbU1Series_def, map_sub, evenLift_coeff_two_mul_add_one, hx_odd,
          zero_sub]
        linarith [sqrtTwoSubSeries_mul_geom_coeff_gt_one k]
      have hv : 1 < dyckProbV1Series.coeff (2 * k + 1) := by
        rw [dyckProbV1Series_def, map_add, evenLift_coeff_two_mul_add_one, hx_odd,
          zero_add]
        exact sqrtTwoSubSeries_mul_geom_coeff_gt_one k
      have hg : dyckProbGSeries.coeff (2 * k + 1) < -2 := by
        rw [dyckProbGSeries_def, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
          evenLift_coeff_two_mul_add_one, hx_odd, zero_sub]
        linarith [hsqrt_geom2_pos k]
      have hr : dyckProbRSeries.coeff (2 * k + 1) < 0 := by
        rw [dyckProbRSeries_def, map_sub, PowerSeries.coeff_smul,
          PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul, evenLift_coeff_two_mul_add_one,
          hx_odd, mul_zero, zero_sub]
        have hpos := pos_coeffs_mul (pos_coeffs_mul hgeom_pos hgeom_pos) hgeom_pos k
        linarith
      exact ⟨by linarith, by linarith, by linarith, hr.ne⟩
  have hpu := scalarSeriesProjOne_eq_geom_of_coeff_ne_zero fun n => (hnonzero n).1
  have hpv := scalarSeriesProjOne_eq_geom_of_coeff_ne_zero fun n => (hnonzero n).2.1
  have hpg := scalarSeriesProjOne_eq_geom_of_coeff_ne_zero fun n => (hnonzero n).2.2.1
  have hpr := scalarSeriesProjOne_eq_geom_of_coeff_ne_zero fun n => (hnonzero n).2.2.2
  exact ⟨hstanding, hroots, hseries, hnonzero,
    hpu.1, hpv.1, hpg.1, hpr.1, hpu.2, hpv.2, hpg.2, hpr.2⟩

/-- Positive formalization of Lemma 8(d) (`lem:eq1`, `rhbridge.tex:2723, 2769`):
for `X(t) = √t / √n` (`n, t > 0`), the derivative with respect to `t` is
`(1 / 2) * (1 / (√t √n))`. Under the scalar-support projection `\stackrel{1}{=}`
(`rhbridge.tex:2769`), the nonzero scalar prefactor `1 / 2` projects to `1`, yielding
`dX \stackrel{1}{=} (1 / (√t √n)) dt` (whereas the literal equality notation `=` at
`rhbridge.tex:2723, 2782` omits the factor `1 / 2` prior to projection; see
`lemma_eq1_part_d_false`). -/
theorem lemma_eq1_part_d {n t : ℝ} (hn : 0 < n) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => Real.sqrt u / Real.sqrt n)
      ((1 / 2 : ℝ) * (1 / (Real.sqrt t * Real.sqrt n))) t ∧
    ((if (1 / 2 : ℝ) ≠ 0 then (1 : ℝ) else 0) * (1 / (Real.sqrt t * Real.sqrt n)) =
      1 / (Real.sqrt t * Real.sqrt n)) ∧
    ((1 / 2 : ℝ) * (1 / (Real.sqrt t * Real.sqrt n)) ≠
      1 / (Real.sqrt t * Real.sqrt n)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · have hd := (Real.hasDerivAt_sqrt ht.ne').div_const (Real.sqrt n)
    refine hd.congr_deriv ?_
    ring
  · have hden : Real.sqrt t * Real.sqrt n ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr ht).ne' (Real.sqrt_pos.mpr hn).ne'
    intro heq
    have hmul := congrArg (fun z => z * (2 * Real.sqrt t * Real.sqrt n)) heq
    field_simp [hden] at hmul
    norm_num at hmul

end

end Papers.arxiv_2506_02982
