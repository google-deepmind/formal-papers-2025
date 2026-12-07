module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2509_11797.HomogeneousWronskian
public import Papers.arxiv_2509_11797.ThermodynamicLimit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic

/-!
# Homogeneous Partition Function, Singularity-Free Extension, and Finite Thermodynamics

This module formalizes the normalized homogeneous determinant representation (Eqs `(551)`–`(565)`
of Section 2.1) and the finite completely homogeneous canonical ensemble (Section 2.2) of
Cornillault–Belliard (`arXiv:2509.11797v3`, lines 549–615) in Lean under standard Lean axioms:

1. **Factored `homogNormZ` and singularity-free `homogRankOneZ`** (Section 2.1, Eqs `(551)`–
   `(557)`, `(565)`): `homogWronskianDet_eq_homogNormZ`,
   `partitionFn_homog_eq_rankOnePrefactor_mul_homogNormZ` (extended continuously across `x = 0` and
   `x = -c`), `homogRankOneZ`, `partitionFn_homog_eq_homogRankOneZ` (valid for all `u, v : ℂ` and
   all `e, w, s, nVec : SpinSpace`), `partitionFn_homog_diag` (`Z_{nm}^0`), the `1 × 1`
   `tr(B Ĉ) = 0` sharpness witness `homogNormZ_trace_zero_counterexample`, and real bridges
   `homogNormZ_complex_ofReal` and `homogColMatrix_complex_ofReal`.
2. **Finite completely homogeneous canonical ensemble** (Section 2.2, Eqs `(578)`, `(581)`,
   `(593)`, `(597)`, `(604)`): `SpinSpaceReal`, `rankOneTwistReal`, `rankOnePrefactorReal`,
   `finiteDimlessPartitionFn`, `finiteHomogPartitionFnReal`, `finiteDimlessPartitionFn_zero_eq`,
   `finiteFreeEnergy`, `finiteFreeEnergy_eq`, `hasDerivAt_finiteFreeEnergy`,
   `hasDerivAt_deriv_finiteFreeEnergy`, `finiteAvgEnergy_eq`, `finiteEnergyFluct_eq`,
   `finiteHeatCapacity_eq`, and `finiteEntropy_eq`.

## Source correspondence

- Section 2.1 (`arXiv:2509.11797v3`, lines 549–570):
  - Eqs `(551)`–`(557)`: `homogWronskianDet_eq_homogNormZ`,
    `partitionFn_homog_eq_rankOnePrefactor_mul_homogNormZ`, `homogRankOneZ`,
    `partitionFn_homog_eq_homogRankOneZ`.
  - Eq `(565)`: `partitionFn_homog_diag`.
- Section 2.2 (`arXiv:2509.11797v3`, lines 572–615):
  - Eq `(578)`: `finiteDimlessPartitionFn`, `finiteHomogPartitionFnReal`,
    `finiteDimlessPartitionFn_zero_eq`.
  - Eq `(581)`: `finiteFreeEnergy`, `finiteFreeEnergy_eq`.
  - Eqs `(593)`, `(597)`, `(604)`: `finiteAvgEnergy_eq`, `finiteEnergyFluct_eq`,
    `finiteHeatCapacity_eq`, `finiteEntropy_eq`.

## Formalization Notes

- Section 2.1, Eq `(557)`: when `tr(B Ĉ) = 0`, `1 - β` has a `0 / 0`
  singularity (`homogNormZ_trace_zero_counterexample`), while `homogRankOneZ` absorbs `tr(B Ĉ)` into
  the determinant rows and extends Eq `(557)` to all boundary twists.
- Section 2.2, Eqs `(581)`–`(604)`: `F_{nm}^{tot}` assumes `T ≠ 0`, `k_B ≠ 0`, and positivity of
  the relevant traces so that `Real.log` avoids totalization singularities.
-/

public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2509_11797

/-! ### 1. Factored `homogNormZ`, singularity-free `homogRankOneZ`, and diagonal `Z^0` -/

private lemma sum_fin_row_col_exp' (r d : ℕ) :
    (∑ i : Fin r, (d + i.1 + 1)) + (∑ j : Fin r, j.1) = r * (d + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

private lemma sum_fin_row_col_c_exp (r d : ℕ) :
    (∑ i : Fin r, (d + i.1)) + (∑ j : Fin r, j.1) = r * (d + r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rcases r with _ | r'
    · simp
    · have hsub1 : d + (r' + 1) - 1 = d + r' := by omega
      have hsub2 : d + (r' + 1 + 1) - 1 = d + (r' + 1) := by omega
      rw [hsub1] at ih
      rw [hsub2]
      calc
        ((∑ i : Fin (r' + 1), (d + i.1)) + (d + (r' + 1))) +
            ((∑ j : Fin (r' + 1), j.1) + (r' + 1))
            = ((∑ i : Fin (r' + 1), (d + i.1)) + ∑ j : Fin (r' + 1), j.1) +
                (d + (r' + 1) + (r' + 1)) := by ring
        _ = (r' + 1) * (d + r') + (d + (r' + 1) + (r' + 1)) := by rw [ih]
        _ = (r' + 1 + 1) * (d + (r' + 1)) := by ring

private lemma min_mul_dist_add_min' (n m : ℕ) :
    min n m * (Nat.dist n m + min n m) = n * m := by
  rcases le_total n m with h | h
  · rw [min_eq_left h, Nat.dist_eq_sub_of_le h, Nat.sub_add_cancel h]
  · rw [min_eq_right h, Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.sub_add_cancel h, mul_comm]

private lemma min_mul_dist_add_min_sub_one {n m : ℕ} (hnm : n ≤ m) :
    n * (Nat.dist n m + n - 1) = n * (m - 1) := by
  rw [Nat.dist_eq_sub_of_le hnm, Nat.sub_add_cancel hnm]

/-- Equivalence `homogWronskianDet c β n m u v = homogNormZ ℂ c β n m (u - v)` (Eqs `(551)`–
`(557)`) whenever `c ≠ 0`, `u ≠ v`, and `u - v + c ≠ 0`. -/
theorem homogWronskianDet_eq_homogNormZ {c : ℂ} (hc : c ≠ 0) (β : ℂ) (n m : ℕ) {u v : ℂ}
    (huv : u ≠ v) (huvc : u - v + c ≠ 0) :
    homogWronskianDet c β n m u v = homogNormZ ℂ c β n m (u - v) := by
  suffices hle : ∀ {a b : ℕ} {u' v' : ℂ}, a ≤ b → u' ≠ v' → u' - v' + c ≠ 0 →
      homogWronskianDet c β a b u' v' = homogNormZ ℂ c β a b (u' - v') by
    by_cases hnm : n ≤ m
    · exact hle hnm huv huvc
    · have hmn : m ≤ n := Nat.le_of_not_ge hnm
      rw [← homogWronskianDet_neg_swap,
        hle hmn (fun h ↦ huv (neg_inj.mp h).symm)
          (by rw [show (-v) - (-u) + c = u - v + c by ring]; exact huvc),
        show (-v) - (-u) = u - v by ring, homogNormZ_apply, homogNormZ_apply,
        Nat.min_comm, Nat.dist_comm]
  intro a b u' v' hab huv' huvc'
  have hx : u' - v' ≠ 0 := sub_ne_zero.mpr huv'
  have hphi : phiOne c (u' - v') ≠ 0 := by
    rw [phiOne_eq_sq_div hx huvc']
    exact div_ne_zero (pow_ne_zero 2 hc) (mul_ne_zero hx huvc')
  rw [homogWronskianDet_eq_tauHankel_le hc β hab u' v', tauHankel_apply, homogNormZ_apply]
  set x := u' - v'
  set d := b - a
  have hdist : Nat.dist a b = d := Nat.dist_eq_sub_of_le hab
  have hmin : min a b = a := Nat.min_eq_left hab
  let D₁ : Matrix (Fin a) (Fin a) ℂ := Matrix.diagonal fun i ↦
    (-1 : ℂ) ^ (d + i.1) * (i.1.factorial : ℂ) * (phiOne c x ^ (d + i.1 + 1) / c ^ (d + i.1))
  let D₂ : Matrix (Fin a) (Fin a) ℂ := Matrix.diagonal fun j ↦
    (-1 : ℂ) ^ j.1 * ((d + j.1).factorial : ℂ) * (phiOne c x ^ j.1 / c ^ j.1)
  have hmat :
      (Matrix.of fun i j : Fin (min a b) ↦
        iteratedDeriv (Nat.dist a b + i.1 + j.1) (phiBeta c β) x) =
      (D₁ * (Matrix.of fun i j : Fin a ↦
        ((d + i.1 + j.1).choose i.1 : ℂ) *
          ((1 + x / c) ^ (d + i.1 + j.1 + 1) - β * (x / c) ^ (d + i.1 + j.1 + 1))) * D₂).submatrix
        (finCongr hmin) (finCongr hmin) := by
    ext i j
    have hidx : (finCongr hmin i).1 = i.1 := rfl
    have hjdx : (finCongr hmin j).1 = j.1 := rfl
    rw [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.of_apply, hdist, hidx, hjdx]
    rw [iteratedDeriv_phiBeta_factored β (d + i.1 + j.1) hc hx huvc']
    have hfac : ((d + i.1 + j.1).factorial : ℂ) =
        ((d + i.1 + j.1).choose i.1 : ℂ) * (i.1.factorial : ℂ) * ((d + j.1).factorial : ℂ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : i.1 ≤ d + i.1 + j.1)
      rw [show d + i.1 + j.1 - i.1 = d + j.1 by omega] at hnat
      exact_mod_cast hnat.symm
    have hpow_phi : phiOne c x ^ (d + i.1 + j.1 + 1) =
        phiOne c x ^ (d + i.1 + 1) * phiOne c x ^ j.1 := by
      rw [← pow_add]; congr 1; omega
    have hpow_c : c ^ (d + i.1 + j.1) = c ^ (d + i.1) * c ^ j.1 := by
      rw [← pow_add]
    have hpow_neg : (-1 : ℂ) ^ (d + i.1 + j.1) = (-1 : ℂ) ^ (d + i.1) * (-1 : ℂ) ^ j.1 := by
      rw [← pow_add]
    rw [hfac, hpow_phi, hpow_c, hpow_neg]
    ring
  rw [hmat, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul]
  have hd1 : D₁.det = (-1 : ℂ) ^ (a * d) * (∏ i : Fin a, (-1 : ℂ) ^ i.1) *
      (∏ i : Fin a, (i.1.factorial : ℂ)) *
      phiOne c x ^ (∑ i : Fin a, (d + i.1 + 1)) / c ^ (∑ i : Fin a, (d + i.1)) := by
    rw [Matrix.det_diagonal]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib]
    have hpow_d : (∏ i : Fin a, (-1 : ℂ) ^ (d + i.1)) =
        (-1 : ℂ) ^ (a * d) * ∏ i : Fin a, (-1 : ℂ) ^ i.1 := by
      simp_rw [pow_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← pow_mul, mul_comm d a]
    rw [hpow_d]
    simp_rw [Finset.prod_pow_eq_pow_sum]
    ring
  have hd2 : D₂.det = (∏ j : Fin a, (-1 : ℂ) ^ j.1) * (∏ j : Fin a, ((d + j.1).factorial : ℂ)) *
      phiOne c x ^ (∑ j : Fin a, j.1) / c ^ (∑ j : Fin a, j.1) := by
    rw [Matrix.det_diagonal]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib]
    simp_rw [Finset.prod_pow_eq_pow_sum]
    ring
  have hneg_sq : (∏ i : Fin a, (-1 : ℂ) ^ i.1) * (∏ j : Fin a, (-1 : ℂ) ^ j.1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsign : (-1 : ℂ) ^ ((b - a) * (b + 1)) * (-1 : ℂ) ^ (a * d) = 1 := by
    have heven : 2 ∣ ((b - a) * (b + 1) + a * d) := by
      dsimp only [d]
      rw [show (b - a) * (b + 1) + a * (b - a) = (b - a) * (a + b + 1) by ring]
      rcases Nat.even_or_odd (b - a) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (a + b + 1), by rw [hk]; ring⟩
      · have hsum : a + b = 2 * a + (b - a) := by omega
        exact ⟨(b - a) * (a + k + 1), by rw [hsum, hk]; ring⟩
    rcases heven with ⟨q, hq⟩
    rw [← pow_add, hq, pow_mul, neg_one_sq, one_pow]
  have hphi_tot : phiOne c x ^ (∑ i : Fin a, (d + i.1 + 1)) * phiOne c x ^ (∑ j : Fin a, j.1) =
      phiOne c x ^ (a * b) := by
    have hmul_ab : a * (d + a) = a * b := by
      calc
        a * (d + a) = min a b * (Nat.dist a b + min a b) := by rw [hmin, hdist]
        _ = a * b := min_mul_dist_add_min' a b
    rw [← pow_add, sum_fin_row_col_exp', hmul_ab]
  have hc_tot : c ^ (∑ i : Fin a, (d + i.1)) * c ^ (∑ j : Fin a, j.1) = c ^ (a * (b - 1)) := by
    rw [← pow_add, sum_fin_row_col_c_exp, ← hdist, min_mul_dist_add_min_sub_one hab]
  have hmat_cast :
      (Matrix.of fun i j : Fin a ↦ ((d + i.1 + j.1).choose i.1 : ℂ) *
          ((1 + x / c) ^ (d + i.1 + j.1 + 1) - β * (x / c) ^ (d + i.1 + j.1 + 1))).det =
      (Matrix.of fun i j : Fin (min a b) ↦ ((Nat.dist a b + i.1 + j.1).choose i.1 : ℂ) *
          ((1 + x / c) ^ (Nat.dist a b + i.1 + j.1 + 1) -
            β * (x / c) ^ (Nat.dist a b + i.1 + j.1 + 1))).det := by
    rw [← Matrix.det_submatrix_equiv_self (finCongr hmin)]
    congr 1; ext i j; simp [hdist]
  have hfac1_ne : (∏ k : Fin a, (k.1.factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2_ne : (∏ k : Fin a, ((d + k.1).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hphi_pow_ne : phiOne c x ^ (a * b) ≠ 0 := pow_ne_zero _ hphi
  have hc_pow_ne : c ^ (a * (b - 1)) ≠ 0 := pow_ne_zero _ hc
  have hc_d_ne : c ^ (∑ i : Fin a, (d + i.1)) ≠ 0 := pow_ne_zero _ hc
  have hc_j_ne : c ^ (∑ j : Fin a, j.1) ≠ 0 := pow_ne_zero _ hc
  have hfac_prod :
      (∏ k : Fin a, ((k.1.factorial : ℂ) * ((b - a + k.1).factorial : ℂ))) =
        (∏ k : Fin a, (k.1.factorial : ℂ)) * ∏ k : Fin a, ((d + k.1).factorial : ℂ) :=
    Finset.prod_mul_distrib
  rw [hd1, hd2, ← hmat_cast, hfac_prod]
  set Mdet := (Matrix.of fun i j : Fin a ↦
    ((d + i.1 + j.1).choose i.1 : ℂ) *
      ((1 + x / c) ^ (d + i.1 + j.1 + 1) - β * (x / c) ^ (d + i.1 + j.1 + 1))).det
  calc
    (-1 : ℂ) ^ ((b - a) * (b + 1)) / phiOne c x ^ (a * b) * c ^ (a * (b - 1)) /
        ((∏ k : Fin a, (k.1.factorial : ℂ)) * ∏ k : Fin a, ((d + k.1).factorial : ℂ)) *
        (((-1 : ℂ) ^ (a * d) * (∏ i : Fin a, (-1 : ℂ) ^ i.1) *
            (∏ i : Fin a, (i.1.factorial : ℂ)) *
            phiOne c x ^ (∑ i : Fin a, (d + i.1 + 1)) / c ^ (∑ i : Fin a, (d + i.1))) *
          Mdet *
          ((∏ j : Fin a, (-1 : ℂ) ^ j.1) * (∏ j : Fin a, ((d + j.1).factorial : ℂ)) *
            phiOne c x ^ (∑ j : Fin a, j.1) / c ^ (∑ j : Fin a, j.1)))
        = ((-1 : ℂ) ^ ((b - a) * (b + 1)) * (-1 : ℂ) ^ (a * d)) *
            ((∏ i : Fin a, (-1 : ℂ) ^ i.1) * (∏ j : Fin a, (-1 : ℂ) ^ j.1)) *
            ((phiOne c x ^ (∑ i : Fin a, (d + i.1 + 1)) * phiOne c x ^ (∑ j : Fin a, j.1)) /
              phiOne c x ^ (a * b)) *
            (c ^ (a * (b - 1)) / (c ^ (∑ i : Fin a, (d + i.1)) * c ^ (∑ j : Fin a, j.1))) *
            Mdet := by
          field_simp [hphi_pow_ne, hc_d_ne, hc_j_ne, hfac1_ne, hfac2_ne]
    _ = 1 * 1 * 1 * 1 * Mdet := by
          rw [hsign, hneg_sq, hphi_tot, hc_tot, div_self hphi_pow_ne, div_self hc_pow_ne]
    _ = Mdet := by ring

/-- Singularity-free homogeneous rank-one partition function polynomial `homogRankOneZ`
absorbing `tr(B Ĉ)` into each determinant row, avoiding the `(1 - β) = 0 / 0` division when
`tr(B Ĉ) = 0`. -/
noncomputable def homogRankOneZ (c : ℂ) (n m : ℕ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ)
    (x : ℂ) : ℂ :=
  (if n ≤ m then Chat.trace ^ (m - n) else B.trace ^ (n - m)) *
    (Matrix.of fun i j : Fin (min n m) ↦
      ((Nat.dist n m + i.1 + j.1).choose i.1 : ℂ) *
        ((B * Chat).trace * (1 + x / c) ^ (Nat.dist n m + i.1 + j.1 + 1) -
          ((B * Chat).trace - B.trace * Chat.trace) *
            (x / c) ^ (Nat.dist n m + i.1 + j.1 + 1))).det

/-- Unapplied unfolding identity for `homogRankOneZ`. -/
theorem homogRankOneZ_def (c : ℂ) (n m : ℕ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    homogRankOneZ c n m B Chat = fun x ↦
      (if n ≤ m then Chat.trace ^ (m - n) else B.trace ^ (n - m)) *
        (Matrix.of fun i j : Fin (min n m) ↦
          ((Nat.dist n m + i.1 + j.1).choose i.1 : ℂ) *
            ((B * Chat).trace * (1 + x / c) ^ (Nat.dist n m + i.1 + j.1 + 1) -
              ((B * Chat).trace - B.trace * Chat.trace) *
                (x / c) ^ (Nat.dist n m + i.1 + j.1 + 1))).det := by rfl

/-- Pointwise evaluation of `homogRankOneZ`. -/
@[simp, grind =]
theorem homogRankOneZ_apply (c : ℂ) (n m : ℕ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) (x : ℂ) :
    homogRankOneZ c n m B Chat x =
      (if n ≤ m then Chat.trace ^ (m - n) else B.trace ^ (n - m)) *
        (Matrix.of fun i j : Fin (min n m) ↦
          ((Nat.dist n m + i.1 + j.1).choose i.1 : ℂ) *
            ((B * Chat).trace * (1 + x / c) ^ (Nat.dist n m + i.1 + j.1 + 1) -
              ((B * Chat).trace - B.trace * Chat.trace) *
                (x / c) ^ (Nat.dist n m + i.1 + j.1 + 1))).det := by rfl

/-- Identification `homogRankOneZ c n m B Chat x = rankOnePrefactor n m B Chat * homogNormZ ...`
whenever `(B * Chat).trace ≠ 0`. -/
theorem homogRankOneZ_eq_rankOnePrefactor_mul_homogNormZ (c : ℂ) (n m : ℕ)
    {B Chat : Matrix (Fin 2) (Fin 2) ℂ} (hBC : (B * Chat).trace ≠ 0) (x : ℂ) :
    homogRankOneZ c n m B Chat x =
      rankOnePrefactor n m B Chat * homogNormZ ℂ c (twistBeta B Chat) n m x := by
  have hmul : (B * Chat).trace * twistBeta B Chat = (B * Chat).trace - B.trace * Chat.trace := by
    rw [twistBeta_def, mul_sub, mul_one, mul_div_cancel₀ _ hBC]
  have hmat :
      (Matrix.of fun i j : Fin (min n m) ↦
        ((Nat.dist n m + i.1 + j.1).choose i.1 : ℂ) *
          ((B * Chat).trace * (1 + x / c) ^ (Nat.dist n m + i.1 + j.1 + 1) -
            ((B * Chat).trace - B.trace * Chat.trace) *
              (x / c) ^ (Nat.dist n m + i.1 + j.1 + 1))) =
      (B * Chat).trace • Matrix.of fun i j : Fin (min n m) ↦
        ((Nat.dist n m + i.1 + j.1).choose i.1 : ℂ) *
          ((1 + x / c) ^ (Nat.dist n m + i.1 + j.1 + 1) -
            twistBeta B Chat * (x / c) ^ (Nat.dist n m + i.1 + j.1 + 1)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hmul]
    ring
  rw [homogRankOneZ_apply, hmat, Matrix.det_smul, Fintype.card_fin, ← homogNormZ_apply,
    rankOnePrefactor_apply]
  ring

/-- At `x = 0`, `homogRankOneZ` evaluates to `rankOnePrefactor n m B Chat` for all `B, Chat`. -/
theorem homogRankOneZ_zero (c : ℂ) (n m : ℕ) (B Chat : Matrix (Fin 2) (Fin 2) ℂ) :
    homogRankOneZ c n m B Chat 0 = rankOnePrefactor n m B Chat := by
  have hmat :
      (Matrix.of fun i j : Fin (min n m) ↦
        ((Nat.dist n m + i.1 + j.1).choose i.1 : ℂ) *
          ((B * Chat).trace * (1 + (0 : ℂ) / c) ^ (Nat.dist n m + i.1 + j.1 + 1) -
            ((B * Chat).trace - B.trace * Chat.trace) *
              ((0 : ℂ) / c) ^ (Nat.dist n m + i.1 + j.1 + 1))) =
      (B * Chat).trace • binomMatrixR ℂ (min n m) (Nat.dist n m) := by
    ext i j
    simp [zero_pow (Nat.succ_ne_zero _), mul_comm]
  rw [homogRankOneZ_apply, hmat, Matrix.det_smul, Fintype.card_fin, det_binomMatrixR, mul_one,
    rankOnePrefactor_apply]
  ring

private lemma continuous_homogNormZ (c β : ℂ) (n m : ℕ) : Continuous (homogNormZ ℂ c β n m) := by
  rw [homogNormZ_def]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  have hdiv : Continuous fun x : ℂ ↦ x / c := continuous_id.div_const c
  have h1 : Continuous fun x : ℂ ↦ (1 + x / c) ^ (Nat.dist n m + i.1 + j.1 + 1) :=
    ((continuous_const (y := (1 : ℂ))).add hdiv).pow _
  have h2 : Continuous fun x : ℂ ↦ β * (x / c) ^ (Nat.dist n m + i.1 + j.1 + 1) :=
    (continuous_const (y := β)).mul (hdiv.pow _)
  exact (continuous_const (y := ((Nat.dist n m + i.1 + j.1).choose i.1 : ℂ))).mul (h1.sub h2)

/-- Homogeneous partition function Eq `(557)` for all `u, v : ℂ` (including
`u = v` and `u - v + c = 0`), whenever `c ≠ 0` and `tr(B Ĉ) ≠ 0`. -/
theorem partitionFn_homog_eq_rankOnePrefactor_mul_homogNormZ {c : ℂ} (hc : c ≠ 0) (n m : ℕ)
    (e w s nVec : SpinSpace) (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (u v : ℂ) :
    partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)
        (rankOneTwist e w) (rankOneTwist s nVec) =
      rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
        homogNormZ ℂ c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) n m (u - v) := by
  have hcont_at : ContinuousAt
      (fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
        partitionFn c p.1 p.2 (rankOneTwist e w) (rankOneTwist s nVec))
      (fun _ : Fin n ↦ u, fun _ : Fin m ↦ v) :=
    (continuous_partitionFn c n m (rankOneTwist e w) (rankOneTwist s nVec)).continuousAt
  have hp_lim : Filter.Tendsto (fun t : ℝ ↦ (fun _ : Fin n ↦ u + (t : ℂ), fun _ : Fin m ↦ v))
      (𝓝[>] (0 : ℝ)) (𝓝 (fun _ : Fin n ↦ u, fun _ : Fin m ↦ v)) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ fun _ : Fin n ↦ u + (t : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (fun _ : Fin n ↦ u)) := by
      rw [tendsto_pi_nhds]
      intro _
      have h0 : Filter.Tendsto (fun t : ℝ ↦ u + (t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (u + ((0 : ℝ) : ℂ))) :=
        ((continuous_const (y := u)).add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using
        h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact h1.prodMk_nhds tendsto_const_nhds
  have hLHS : Filter.Tendsto
      ((fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
          partitionFn c p.1 p.2 (rankOneTwist e w) (rankOneTwist s nVec)) ∘
        fun t : ℝ ↦ (fun _ : Fin n ↦ u + (t : ℂ), fun _ : Fin m ↦ v))
      (𝓝[>] (0 : ℝ))
      (𝓝 (partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)
        (rankOneTwist e w) (rankOneTwist s nVec))) :=
    hcont_at.tendsto.comp hp_lim
  have hsub : Continuous fun t : ℝ ↦ u + (t : ℂ) - v :=
    ((continuous_const (y := u)).add Complex.continuous_ofReal).sub (continuous_const (y := v))
  have hcont_rhs : Continuous fun t : ℝ ↦
      rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
        homogNormZ ℂ c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) n m
          (u + (t : ℂ) - v) :=
    (continuous_const (y := rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec))).mul
      ((continuous_homogNormZ c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) n m).comp
        hsub)
  have hRHS : Filter.Tendsto
      (fun t : ℝ ↦ rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
        homogNormZ ℂ c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) n m
          (u + (t : ℂ) - v))
      (𝓝[>] (0 : ℝ))
      (𝓝 (rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
        homogNormZ ℂ c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) n m (u - v))) := by
    have h0 := (hcont_rhs.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [Complex.ofReal_zero, add_zero] using h0
  have hne_zero : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) ≠ 0 :=
    Filter.Eventually.mono (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
      fun _ (ht : (0 : ℝ) < _) ↦ Complex.ofReal_ne_zero.mpr ht.ne'
  have hne1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), u + (t : ℂ) ≠ v := by
    have ht1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) ≠ v - u := by
      by_cases hvu : v - u = 0
      · exact hne_zero.mono fun t ht ↦ by rw [hvu]; exact ht
      · exact eventually_nhdsWithin_of_eventually_nhds
          ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).eventually_ne
            (by simpa [Complex.ofReal_zero] using Ne.symm hvu))
    exact ht1.mono fun t ht heq ↦ ht (by linear_combination heq)
  have hne2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), u + (t : ℂ) - v + c ≠ 0 := by
    have ht2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) ≠ -(u - v + c) := by
      by_cases h : -(u - v + c) = 0
      · exact hne_zero.mono fun t ht ↦ by rw [h]; exact ht
      · exact eventually_nhdsWithin_of_eventually_nhds
          ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).eventually_ne
            (by simpa [Complex.ofReal_zero] using Ne.symm h))
    exact ht2.mono fun t ht heq ↦ ht (by linear_combination heq)
  have hev : ((fun p : (Fin n → ℂ) × (Fin m → ℂ) ↦
        partitionFn c p.1 p.2 (rankOneTwist e w) (rankOneTwist s nVec)) ∘
      fun t : ℝ ↦ (fun _ : Fin n ↦ u + (t : ℂ), fun _ : Fin m ↦ v)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
        homogNormZ ℂ c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) n m
          (u + (t : ℂ) - v) :=
    (hne1.and hne2).mono fun t ⟨h1, h2⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [partitionFn_homog_eq_rankOnePrefactor_mul_homogWronskianDet hc e w s nVec hBC h1 h2,
        homogWronskianDet_eq_homogNormZ hc _ n m h1 h2]
  exact tendsto_nhds_unique hLHS (hRHS.congr' hev.symm)

private lemma continuous_finset_sum_homog' {α ι R : Type*} [TopologicalSpace α]
    [TopologicalSpace R] [AddCommMonoid R] [ContinuousAdd R] (s : Finset ι) (f : ι → α → R)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun y ↦ ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_homog' {α ι R : Type*} [TopologicalSpace α]
    [TopologicalSpace R] [CommMonoid R] [ContinuousMul R] (s : Finset ι) (f : ι → α → R)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun y ↦ ∏ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hprod : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_boundaryBra_apply {α : Type*} [TopologicalSpace α] {n m : ℕ}
    {w nVec : α → SpinSpace} (hw : ∀ i, Continuous fun a ↦ w a i)
    (hn : ∀ j, Continuous fun a ↦ nVec a j) (y : LatticeTensor n m) :
    Continuous fun a ↦ boundaryBra (w a) (nVec a) y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp_rw [map_smul, smul_eq_mul, boundaryBra_tprod]
    refine continuous_const.mul (Continuous.mul ?_ ?_)
    · refine continuous_finset_prod_homog' Finset.univ _ fun i _ ↦ ?_
      simp_rw [spinPair_apply]
      exact ((hw 0).mul continuous_const).add ((hw 1).mul continuous_const)
    · refine continuous_finset_prod_homog' Finset.univ _ fun j _ ↦ ?_
      simp_rw [spinPair_apply]
      exact ((hn 0).mul continuous_const).add ((hn 1).mul continuous_const)
  | add x y ihx ihy =>
    simp_rw [map_add]
    exact ihx.add ihy

private lemma continuous_partitionFn_rankOneTwist {α : Type*} [TopologicalSpace α] (c : ℂ)
    (n m : ℕ) (u : Fin n → ℂ) (v : Fin m → ℂ) {e w s nVec : α → SpinSpace}
    (he : ∀ i, Continuous fun a ↦ e a i) (hw : ∀ i, Continuous fun a ↦ w a i)
    (hs : ∀ j, Continuous fun a ↦ s a j) (hn : ∀ j, Continuous fun a ↦ nVec a j) :
    Continuous fun a ↦
      partitionFn c u v (rankOneTwist (e a) (w a)) (rankOneTwist (s a) (nVec a)) := by
  simp_rw [partitionFn_rankOneTwist]
  let basisVec : ((Fin n ⊕ Fin m) → Fin 2) → LatticeTensor n m :=
    fun σ ↦ PiTensorProduct.tprod ℂ fun k ↦ Pi.single (σ k) (1 : ℂ)
  let coeff : α → ((Fin n ⊕ Fin m) → Fin 2) → ℂ := fun a σ ↦
    ∏ k : Fin n ⊕ Fin m, Sum.elim (fun _ ↦ e a (σ k)) (fun _ ↦ s a (σ k)) k
  have hket : ∀ a : α, boundaryKet (n := n) (m := m) (e a) (s a) =
      ∑ σ : (Fin n ⊕ Fin m) → Fin 2, coeff a σ • basisVec σ := by
    intro a
    rw [boundaryKet_def]
    have hvec : Sum.elim (fun _ : Fin n ↦ e a) (fun _ : Fin m ↦ s a) =
        fun k : Fin n ⊕ Fin m ↦
          ∑ b ∈ (Finset.univ : Finset (Fin 2)),
            (Sum.elim (fun _ ↦ e a b) (fun _ ↦ s a b) k) • Pi.single b (1 : ℂ) := by
      ext (i | j) p <;> simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, MultilinearMap.map_sum_finset]
    simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact (PiTensorProduct.tprod ℂ).map_smul_univ
      (fun k ↦ Sum.elim (fun _ ↦ e a (σ k)) (fun _ ↦ s a (σ k)) k)
      (fun k ↦ (Pi.single (σ k) (1 : ℂ) : SpinSpace))
  have hexp : ∀ a : α,
      boundaryBra (w a) (nVec a) (bulkTransferOp c u v (boundaryKet (e a) (s a))) =
        ∑ σ : (Fin n ⊕ Fin m) → Fin 2,
          coeff a σ * boundaryBra (w a) (nVec a) (bulkTransferOp c u v (basisVec σ)) := by
    intro a
    rw [hket a, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [map_smul, smul_eq_mul]
  simp_rw [hexp]
  refine continuous_finset_sum_homog' Finset.univ _ fun σ _ ↦ Continuous.mul ?_
    (continuous_boundaryBra_apply hw hn (bulkTransferOp c u v (basisVec σ)))
  refine continuous_finset_prod_homog' Finset.univ _ fun k _ ↦ ?_
  cases k with
  | inl i => simpa [Sum.elim_inl] using he (σ (Sum.inl i))
  | inr j => simpa [Sum.elim_inr] using hs (σ (Sum.inr j))

private lemma eventually_quad_ne_zero (a b : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ((t : ℂ) ^ 2 + a * (t : ℂ) + b) ≠ 0 := by
  let P : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc2 := congr_arg (fun q : Polynomial ℂ ↦ q.coeff 2) h0
    simp [P] at hc2
  have hfin : ∀ r ∈ P.roots, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) ≠ r := by
    intro r _
    by_cases hr0 : r = 0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
      rw [hr0]; exact Complex.ofReal_ne_zero.mpr ht.ne'
    · exact eventually_nhdsWithin_of_eventually_nhds
        ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).eventually_ne
          (by simpa [Complex.ofReal_zero] using Ne.symm hr0))
  have hall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ r ∈ P.roots.toFinset, (t : ℂ) ≠ r :=
    (Filter.eventually_all_finset P.roots.toFinset).mpr fun r hr ↦
      hfin r (Multiset.mem_toFinset.mp hr)
  refine hall.mono fun t ht heq ↦ ?_
  have hroot : (t : ℂ) ∈ P.roots := by
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    simpa [P] using heq
  exact ht (t : ℂ) (Multiset.mem_toFinset.mpr hroot) rfl

/-- Singularity-free homogeneous partition function identity (Eq `(557)` without the `tr(B Ĉ) ≠ 0`
restriction), valid for ALL `c ≠ 0`, ALL `u, v : ℂ`, and ALL `e, w, s, nVec : SpinSpace`. -/
theorem partitionFn_homog_eq_homogRankOneZ {c : ℂ} (hc : c ≠ 0) (n m : ℕ)
    (e w s nVec : SpinSpace) (u v : ℂ) :
    partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)
        (rankOneTwist e w) (rankOneTwist s nVec) =
      homogRankOneZ c n m (rankOneTwist e w) (rankOneTwist s nVec) (u - v) := by
  let e_t : ℝ → SpinSpace := fun t ↦ e + (t : ℂ) • ketUp
  let w_t : ℝ → SpinSpace := fun t ↦ w + (t : ℂ) • ketUp
  let s_t : ℝ → SpinSpace := fun t ↦ s + (t : ℂ) • ketUp
  let n_t : ℝ → SpinSpace := fun t ↦ nVec + (t : ℂ) • ketUp
  let B_t : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ rankOneTwist (e_t t) (w_t t)
  let C_t : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ rankOneTwist (s_t t) (n_t t)
  have hsp_cont : ∀ v₀ : SpinSpace, ∀ i : Fin 2,
      Continuous fun t : ℝ ↦ (v₀ + (t : ℂ) • ketUp) i := fun v₀ i ↦
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hB_cont : ∀ i j, Continuous fun t : ℝ ↦ B_t t i j := fun i j ↦
    (hsp_cont e i).mul (hsp_cont w j)
  have hC_cont : ∀ i j, Continuous fun t : ℝ ↦ C_t t i j := fun i j ↦
    (hsp_cont s i).mul (hsp_cont nVec j)
  have hB0 : B_t 0 = rankOneTwist e w := by ext i j; simp [B_t, e_t, w_t]
  have hC0 : C_t 0 = rankOneTwist s nVec := by ext i j; simp [C_t, s_t, n_t]
  have hcont_lhs : Continuous fun t : ℝ ↦
      partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v) (B_t t) (C_t t) :=
    continuous_partitionFn_rankOneTwist c n m (fun _ ↦ u) (fun _ ↦ v)
      (hsp_cont e) (hsp_cont w) (hsp_cont s) (hsp_cont nVec)
  have htrB : Continuous fun t : ℝ ↦ (B_t t).trace :=
    (continuous_matrix fun i j ↦ hB_cont i j).matrix_trace
  have htrC : Continuous fun t : ℝ ↦ (C_t t).trace :=
    (continuous_matrix fun i j ↦ hC_cont i j).matrix_trace
  have htrBC : Continuous fun t : ℝ ↦ (B_t t * C_t t).trace :=
    ((continuous_matrix fun i j ↦ hB_cont i j).mul
      (continuous_matrix fun i j ↦ hC_cont i j)).matrix_trace
  have hcont_rhs : Continuous fun t : ℝ ↦ homogRankOneZ c n m (B_t t) (C_t t) (u - v) := by
    simp_rw [homogRankOneZ_apply]
    refine Continuous.mul ?_ (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_))
    · split_ifs
      · exact htrC.pow _
      · exact htrB.pow _
    · exact continuous_const.mul
        ((htrBC.mul continuous_const).sub ((htrBC.sub (htrB.mul htrC)).mul continuous_const))
  have hLHS : Filter.Tendsto
      (fun t : ℝ ↦ partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v) (B_t t) (C_t t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)
        (rankOneTwist e w) (rankOneTwist s nVec))) :=
    (hcont_lhs.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq
      (by rw [hB0, hC0])
  have hRHS : Filter.Tendsto
      (fun t : ℝ ↦ homogRankOneZ c n m (B_t t) (C_t t) (u - v))
      (𝓝[>] (0 : ℝ))
      (𝓝 (homogRankOneZ c n m (rankOneTwist e w) (rankOneTwist s nVec) (u - v))) :=
    (hcont_rhs.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq
      (by rw [hB0, hC0])
  have hev_ne1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), spinPair (n_t t) (e_t t) ≠ 0 := by
    refine (eventually_quad_ne_zero (nVec 0 + e 0) (spinPair nVec e)).mono fun t ht h ↦ ht ?_
    simp only [spinPair_apply, n_t, e_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketUp_zero,
      ketUp_one, mul_one, mul_zero, add_zero] at h ⊢
    linear_combination h
  have hev_ne2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), spinPair (w_t t) (s_t t) ≠ 0 := by
    refine (eventually_quad_ne_zero (w 0 + s 0) (spinPair w s)).mono fun t ht h ↦ ht ?_
    simp only [spinPair_apply, w_t, s_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ketUp_zero,
      ketUp_one, mul_one, mul_zero, add_zero] at h ⊢
    linear_combination h
  have hev : (fun t : ℝ ↦
      partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v) (B_t t) (C_t t)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ homogRankOneZ c n m (B_t t) (C_t t) (u - v) := by
    filter_upwards [hev_ne1, hev_ne2] with t h1 h2
    have hBC_t : (B_t t * C_t t).trace ≠ 0 := by
      dsimp only [B_t, C_t]
      rw [trace_rankOneTwist_mul]
      exact mul_ne_zero h1 h2
    rw [partitionFn_homog_eq_rankOnePrefactor_mul_homogNormZ hc n m (e_t t) (w_t t) (s_t t) (n_t t)
        hBC_t u v,
      ← homogRankOneZ_eq_rankOnePrefactor_mul_homogNormZ c n m hBC_t (u - v)]
  exact tendsto_nhds_unique hLHS (hRHS.congr' hev.symm)

/-- Completely homogeneous diagonal partition function (Eq `(565)`, `Z_{nm}^0(B | Ĉ)`), valid for
ALL `c ≠ 0`, `u : ℂ`, and ALL `e, w, s, nVec : SpinSpace` (including `tr(B Ĉ) = 0`). -/
theorem partitionFn_homog_diag {c : ℂ} (hc : c ≠ 0) (n m : ℕ) (e w s nVec : SpinSpace)
    (u : ℂ) :
    partitionFn c (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ u)
        (rankOneTwist e w) (rankOneTwist s nVec) =
      rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) := by
  rw [partitionFn_homog_eq_homogRankOneZ hc n m e w s nVec u u, sub_self, homogRankOneZ_zero]

/-- Sharpness witness for Eq `(557)`: when `tr(B Ĉ) = 0` and `x ≠ 0` (`c = 1, u = 1, v = 0`,
`B = |1⟩⟨1|`, `Ĉ = |2⟩⟨2|`), `partitionFn = 1 ≠ 0` while `rankOnePrefactor * homogNormZ = 0` due to
totalized division `0 / 0 = 0` in `twistBeta`. -/
theorem homogNormZ_trace_zero_counterexample :
    let e : SpinSpace := ![1, 0]
    let w : SpinSpace := ![1, 0]
    let s : SpinSpace := ![0, 1]
    let nVec : SpinSpace := ![0, 1]
    let B := rankOneTwist e w
    let Chat := rankOneTwist s nVec
    (B * Chat).trace = 0 ∧
      partitionFn 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) B Chat = 1 ∧
      rankOnePrefactor 1 1 B Chat * homogNormZ ℂ 1 (twistBeta B Chat) 1 1 (1 - 0) = 0 ∧
      partitionFn 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) B Chat ≠
        rankOnePrefactor 1 1 B Chat * homogNormZ ℂ 1 (twistBeta B Chat) 1 1 (1 - 0) := by
  intro e w s nVec B Chat
  have htrB : B.trace = 1 := by simp [B, trace_rankOneTwist, spinPair_apply, e, w]
  have htrC : Chat.trace = 1 := by simp [Chat, trace_rankOneTwist, spinPair_apply, s, nVec]
  have htrBC : (B * Chat).trace = 0 := by
    simp [B, Chat, trace_rankOneTwist_mul, spinPair_apply, e, w, s, nVec]
  have hZ : partitionFn 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) B Chat = 1 := by
    rw [partitionFn_homog_eq_homogRankOneZ one_ne_zero 1 1 e w s nVec 1 0, sub_zero,
      homogRankOneZ_apply, Nat.dist_self, min_self, Nat.sub_self, pow_zero, Matrix.det_fin_one]
    simp only [le_rfl, ↓reduceIte, Matrix.of_apply, Fin.val_zero, add_zero, zero_add,
      Nat.choose_self, Nat.cast_one, div_one, pow_one, mul_one, one_mul]
    rw [show (rankOneTwist e w * rankOneTwist s nVec).trace = (B * Chat).trace from rfl,
      show (rankOneTwist e w).trace = B.trace from rfl,
      show (rankOneTwist s nVec).trace = Chat.trace from rfl,
      htrBC, htrB, htrC]
    norm_num
  have hRHS : rankOnePrefactor 1 1 B Chat * homogNormZ ℂ 1 (twistBeta B Chat) 1 1 (1 - 0) = 0 := by
    simp [rankOnePrefactor_apply, htrBC]
  refine ⟨htrBC, hZ, hRHS, ?_⟩
  rw [hZ, hRHS]
  norm_num

/-- Compatibility bridge between `homogNormZ ℝ` and `homogNormZ ℂ`. -/
theorem homogNormZ_complex_ofReal (c β : ℝ) (n m : ℕ) (x : ℝ) :
    ((homogNormZ ℝ c β n m x : ℝ) : ℂ) = homogNormZ ℂ c β n m x := by
  rw [homogNormZ_apply, homogNormZ_apply]
  change (Complex.ofRealHom) (Matrix.of fun i j : Fin (min n m) ↦ _).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Compatibility bridge between `homogColMatrix ℝ` and `homogColMatrix ℂ`. -/
theorem homogColMatrix_complex_ofReal (c β : ℝ) (n m : ℕ) (x : ℝ) :
    (homogColMatrix ℝ c β n m x).map Complex.ofReal = homogColMatrix ℂ c β n m x := by
  ext i j
  simp

/-! ### 2. Finite completely homogeneous canonical ensemble (Section 2.2) -/

/-- Two-dimensional real spin space `ℝ²`. -/
abbrev SpinSpaceReal : Type := Fin 2 → ℝ

/-- Real rank-one boundary twist matrix `|ket⟩⟨bra|` on `SpinSpaceReal`. -/
def rankOneTwistReal (ket bra : SpinSpaceReal) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun s t ↦ ket s * bra t

/-- Unapplied unfolding identity for `rankOneTwistReal`. -/
theorem rankOneTwistReal_def (ket bra : SpinSpaceReal) :
    rankOneTwistReal ket bra = Matrix.of fun s t ↦ ket s * bra t := by rfl

/-- Entrywise evaluation of `rankOneTwistReal`. -/
@[simp, grind =]
theorem rankOneTwistReal_apply (ket bra : SpinSpaceReal) (s t : Fin 2) :
    rankOneTwistReal ket bra s t = ket s * bra t := by rfl

/-- Real rank-one boundary prefactor `Z_{nm}^0(B | Ĉ)` over `ℝ`. -/
def rankOnePrefactorReal (n m : ℕ) (B Chat : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (B * Chat).trace ^ min n m * if n ≤ m then Chat.trace ^ (m - n) else B.trace ^ (n - m)

/-- Unapplied unfolding identity for `rankOnePrefactorReal`. -/
theorem rankOnePrefactorReal_def (n m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    rankOnePrefactorReal n m B = fun Chat ↦
      (B * Chat).trace ^ min n m * if n ≤ m then Chat.trace ^ (m - n) else B.trace ^ (n - m) := by
  rfl

/-- Pointwise evaluation of `rankOnePrefactorReal`. -/
@[simp, grind =]
theorem rankOnePrefactorReal_apply (n m : ℕ) (B Chat : Matrix (Fin 2) (Fin 2) ℝ) :
    rankOnePrefactorReal n m B Chat =
      (B * Chat).trace ^ min n m * if n ≤ m then Chat.trace ^ (m - n) else B.trace ^ (n - m) := by
  rfl

/-- Coercion compatibility `((rankOnePrefactorReal n m B Chat : ℝ) : ℂ) = rankOnePrefactor ...`. -/
theorem ofReal_rankOnePrefactorReal (n m : ℕ) (B Chat : Matrix (Fin 2) (Fin 2) ℝ) :
    ((rankOnePrefactorReal n m B Chat : ℝ) : ℂ) =
      rankOnePrefactor n m (B.map Complex.ofReal) (Chat.map Complex.ofReal) := by
  rw [rankOnePrefactorReal_apply, rankOnePrefactor_apply]
  have htrB : ((B.trace : ℝ) : ℂ) = (B.map Complex.ofReal).trace := by
    simp [Matrix.trace, Matrix.diag]
  have htrC : ((Chat.trace : ℝ) : ℂ) = (Chat.map Complex.ofReal).trace := by
    simp [Matrix.trace, Matrix.diag]
  have htrBC :
      (((B * Chat).trace : ℝ) : ℂ) = (B.map Complex.ofReal * Chat.map Complex.ofReal).trace := by
    have hmul : (B * Chat).map Complex.ofReal = B.map Complex.ofReal * Chat.map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    rw [← hmul]
    simp [Matrix.trace, Matrix.diag]
  rw [← htrB, ← htrC, ← htrBC]
  split_ifs <;> simp

/-- Non-dimensionless homogeneous partition function `c^{nm} Z_{nm}(x | 0 | B | Ĉ)` with
Boltzmann weight `c = exp(-ε / (k_B T))` (`article_hiver_2024.tex:576–578`). -/
noncomputable def finiteDimlessPartitionFn (n m : ℕ) (kB ε T x : ℝ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((boltzmannWeight ε kB T : ℂ) ^ (n * m)) *
    partitionFn (boltzmannWeight ε kB T) (fun _ : Fin n ↦ (x : ℂ)) (fun _ : Fin m ↦ (0 : ℂ))
      (B.map Complex.ofReal) (Chat.map Complex.ofReal)

/-- Unapplied unfolding identity for `finiteDimlessPartitionFn`. -/
theorem finiteDimlessPartitionFn_def (n m : ℕ) (kB ε T : ℝ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℝ) :
    finiteDimlessPartitionFn n m kB ε T (B := B) (Chat := Chat) = fun x : ℝ ↦
      ((boltzmannWeight ε kB T : ℂ) ^ (n * m)) *
        partitionFn (boltzmannWeight ε kB T) (fun _ : Fin n ↦ (x : ℂ)) (fun _ : Fin m ↦ (0 : ℂ))
          (B.map Complex.ofReal) (Chat.map Complex.ofReal) := by rfl

/-- Pointwise evaluation of `finiteDimlessPartitionFn`. -/
@[simp, grind =]
theorem finiteDimlessPartitionFn_apply (n m : ℕ) (kB ε T x : ℝ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℝ) :
    finiteDimlessPartitionFn n m kB ε T x B Chat =
      ((boltzmannWeight ε kB T : ℂ) ^ (n * m)) *
        partitionFn (boltzmannWeight ε kB T) (fun _ : Fin n ↦ (x : ℂ)) (fun _ : Fin m ↦ (0 : ℂ))
          (B.map Complex.ofReal) (Chat.map Complex.ofReal) := by rfl

/-- Real completely homogeneous physical partition function `Z_{nm}(0 | B | Ĉ) = Z_{nm}^0 * c^{nm}`
at `x = 0` (`article_hiver_2024.tex:578`). -/
noncomputable def finiteHomogPartitionFnReal (n m : ℕ) (kB ε : ℝ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) : ℝ :=
  rankOnePrefactorReal n m B Chat * (boltzmannWeight ε kB T) ^ (n * m)

/-- Unapplied unfolding identity for `finiteHomogPartitionFnReal`. -/
theorem finiteHomogPartitionFnReal_def (n m : ℕ) (kB ε : ℝ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℝ) :
    finiteHomogPartitionFnReal n m kB ε B Chat = fun T ↦
      rankOnePrefactorReal n m B Chat * (boltzmannWeight ε kB T) ^ (n * m) := by rfl

/-- Pointwise evaluation of `finiteHomogPartitionFnReal`. -/
@[simp, grind =]
theorem finiteHomogPartitionFnReal_apply (n m : ℕ) (kB ε : ℝ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) :
    finiteHomogPartitionFnReal n m kB ε B Chat T =
      rankOnePrefactorReal n m B Chat * (boltzmannWeight ε kB T) ^ (n * m) := by rfl

/-- Eq `(578)`: for real rank-one twists `B = |e⟩⟨w|`, `Ĉ = |s⟩⟨n|` and `x = 0`,
`finiteDimlessPartitionFn` equals `(Z_{nm}^0 * exp(-ε / (k_B T))^{nm} : ℝ)`. -/
theorem finiteDimlessPartitionFn_zero_eq (n m : ℕ) (kB ε T : ℝ)
    (e w s nVec : SpinSpaceReal) :
    finiteDimlessPartitionFn n m kB ε T 0 (rankOneTwistReal e w) (rankOneTwistReal s nVec) =
      ((finiteHomogPartitionFnReal n m kB ε (rankOneTwistReal e w)
        (rankOneTwistReal s nVec) T : ℝ) : ℂ) := by
  have hc : (boltzmannWeight ε kB T : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (boltzmannWeight_pos ε kB T).ne'
  have hB : (rankOneTwistReal e w).map Complex.ofReal =
      rankOneTwist (Complex.ofReal ∘ e) (Complex.ofReal ∘ w) := by ext i j; simp
  have hC : (rankOneTwistReal s nVec).map Complex.ofReal =
      rankOneTwist (Complex.ofReal ∘ s) (Complex.ofReal ∘ nVec) := by ext i j; simp
  rw [finiteDimlessPartitionFn_apply, finiteHomogPartitionFnReal_apply, Complex.ofReal_mul,
    Complex.ofReal_pow, ofReal_rankOnePrefactorReal, hB, hC, Complex.ofReal_zero,
    partitionFn_homog_diag hc n m (Complex.ofReal ∘ e) (Complex.ofReal ∘ w)
      (Complex.ofReal ∘ s) (Complex.ofReal ∘ nVec) 0]
  ring

/-- Total canonical free energy `F_{nm}^{tot}(T) = -k_B T ln(Z_{nm}(0 | B | Ĉ))` of the finite
completely homogeneous lattice (`article_hiver_2024.tex:579`). -/
noncomputable def finiteFreeEnergy (n m : ℕ) (kB ε : ℝ)
    (B Chat : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) : ℝ :=
  -kB * T * Real.log (finiteHomogPartitionFnReal n m kB ε B Chat T)

/-- Unapplied unfolding identity for `finiteFreeEnergy`. -/
theorem finiteFreeEnergy_def (n m : ℕ) (kB ε : ℝ) (B Chat : Matrix (Fin 2) (Fin 2) ℝ) :
    finiteFreeEnergy n m kB ε B Chat = fun T ↦
      -kB * T * Real.log (finiteHomogPartitionFnReal n m kB ε B Chat T) := by rfl

/-- Pointwise evaluation of `finiteFreeEnergy`. -/
@[simp, grind =]
theorem finiteFreeEnergy_apply (n m : ℕ) (kB ε : ℝ) (B Chat : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) :
    finiteFreeEnergy n m kB ε B Chat T =
      -kB * T * Real.log (finiteHomogPartitionFnReal n m kB ε B Chat T) := by rfl

private lemma rankOnePrefactorReal_pos {n m : ℕ} {B Chat : Matrix (Fin 2) (Fin 2) ℝ}
    (hBC : 0 < min n m → 0 < (B * Chat).trace)
    (hC : n < m → 0 < Chat.trace) (hB : m < n → 0 < B.trace) :
    0 < rankOnePrefactorReal n m B Chat := by
  rw [rankOnePrefactorReal_apply]
  have h1 : 0 < (B * Chat).trace ^ min n m := by
    rcases Nat.eq_zero_or_pos (min n m) with h0 | hpos
    · rw [h0, pow_zero]; exact one_pos
    · exact pow_pos (hBC hpos) _
  have h2 : 0 < if n ≤ m then Chat.trace ^ (m - n) else B.trace ^ (n - m) := by
    by_cases hnm : n ≤ m
    · simp only [hnm, ↓reduceIte]
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · simp
      · exact pow_pos (hC hlt) _
    · simp only [hnm, ↓reduceIte]
      exact pow_pos (hB (Nat.lt_of_not_ge hnm)) _
  exact mul_pos h1 h2

private lemma log_rankOnePrefactorReal {n m : ℕ} {B Chat : Matrix (Fin 2) (Fin 2) ℝ}
    (hBC : 0 < min n m → 0 < (B * Chat).trace)
    (hC : n < m → 0 < Chat.trace) (hB : m < n → 0 < B.trace) :
    Real.log (rankOnePrefactorReal n m B Chat) =
      (min n m : ℝ) * Real.log (B * Chat).trace +
        (Nat.dist n m : ℝ) * if n ≤ m then Real.log Chat.trace else Real.log B.trace := by
  rw [rankOnePrefactorReal_apply]
  have h1 : 0 < (B * Chat).trace ^ min n m := by
    rcases Nat.eq_zero_or_pos (min n m) with h0 | hpos
    · rw [h0, pow_zero]; exact one_pos
    · exact pow_pos (hBC hpos) _
  have h2 : 0 < if n ≤ m then Chat.trace ^ (m - n) else B.trace ^ (n - m) := by
    by_cases hnm : n ≤ m
    · simp only [hnm, ↓reduceIte]
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · simp
      · exact pow_pos (hC hlt) _
    · simp only [hnm, ↓reduceIte]
      exact pow_pos (hB (Nat.lt_of_not_ge hnm)) _
  rw [Real.log_mul h1.ne' h2.ne']
  congr 1
  · rw [Real.log_pow, Nat.cast_min]
  · by_cases hnm : n ≤ m
    · rw [Nat.dist_eq_sub_of_le hnm]
      simp only [hnm, ↓reduceIte, Real.log_pow]
    · have hmn : m ≤ n := Nat.le_of_not_ge hnm
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hmn]
      simp only [hnm, ↓reduceIte, Real.log_pow]

/-- Explicit bulk-plus-boundary decomposition of `finiteFreeEnergy` (Eq `(581)`). -/
theorem finiteFreeEnergy_eq {n m : ℕ} {kB ε T : ℝ} {B Chat : Matrix (Fin 2) (Fin 2) ℝ}
    (hkB : kB ≠ 0) (hT : T ≠ 0)
    (hBC : 0 < min n m → 0 < (B * Chat).trace)
    (hC : n < m → 0 < Chat.trace) (hB : m < n → 0 < B.trace) :
    finiteFreeEnergy n m kB ε B Chat T =
      (n * m : ℝ) * ε - kB * T *
        ((min n m : ℝ) * Real.log (B * Chat).trace +
          (Nat.dist n m : ℝ) * if n ≤ m then Real.log Chat.trace else Real.log B.trace) := by
  have hz0 : 0 < rankOnePrefactorReal n m B Chat := rankOnePrefactorReal_pos hBC hC hB
  have hbw : 0 < (boltzmannWeight ε kB T) ^ (n * m) := pow_pos (boltzmannWeight_pos ε kB T) _
  rw [finiteFreeEnergy_apply, finiteHomogPartitionFnReal_apply, Real.log_mul hz0.ne' hbw.ne',
    Real.log_pow, boltzmannWeight_apply, Real.log_exp, log_rankOnePrefactorReal hBC hC hB]
  push_cast
  field_simp [hkB, hT]
  ring

private lemma finiteFreeEnergy_eventuallyEq_affine {n m : ℕ} {kB ε T : ℝ}
    {B Chat : Matrix (Fin 2) (Fin 2) ℝ} (hkB : kB ≠ 0) (hT : T ≠ 0)
    (hBC : 0 < min n m → 0 < (B * Chat).trace)
    (hC : n < m → 0 < Chat.trace) (hB : m < n → 0 < B.trace) :
    finiteFreeEnergy n m kB ε B Chat =ᶠ[𝓝 T]
      fun t ↦ (n * m : ℝ) * ε - kB * t *
        ((min n m : ℝ) * Real.log (B * Chat).trace +
          (Nat.dist n m : ℝ) * if n ≤ m then Real.log Chat.trace else Real.log B.trace) := by
  filter_upwards [isOpen_ne.mem_nhds hT] with t ht
  exact finiteFreeEnergy_eq hkB ht hBC hC hB

/-- First temperature derivative of `finiteFreeEnergy`. -/
theorem hasDerivAt_finiteFreeEnergy {n m : ℕ} {kB ε T : ℝ} {B Chat : Matrix (Fin 2) (Fin 2) ℝ}
    (hkB : kB ≠ 0) (hT : T ≠ 0)
    (hBC : 0 < min n m → 0 < (B * Chat).trace)
    (hC : n < m → 0 < Chat.trace) (hB : m < n → 0 < B.trace) :
    HasDerivAt (finiteFreeEnergy n m kB ε B Chat)
      (-kB * ((min n m : ℝ) * Real.log (B * Chat).trace +
        (Nat.dist n m : ℝ) * if n ≤ m then Real.log Chat.trace else Real.log B.trace)) T := by
  rw [(finiteFreeEnergy_eventuallyEq_affine hkB hT hBC hC hB).hasDerivAt_iff]
  let L : ℝ := (min n m : ℝ) * Real.log (B * Chat).trace +
    (Nat.dist n m : ℝ) * if n ≤ m then Real.log Chat.trace else Real.log B.trace
  have hlin : HasDerivAt (fun t : ℝ ↦ (n * m : ℝ) * ε - kB * t * L) (-kB * L) T := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (kB * L) * t) (kB * L) T := by
      simpa using (hasDerivAt_id' T).const_mul (kB * L)
    convert (hasDerivAt_const T ((n * m : ℝ) * ε)).fun_sub hmul using 1
    · ext t; ring
    · ring
  exact hlin

/-- Second temperature derivative of `finiteFreeEnergy` vanishes identically. -/
theorem hasDerivAt_deriv_finiteFreeEnergy {n m : ℕ} {kB ε T : ℝ}
    {B Chat : Matrix (Fin 2) (Fin 2) ℝ} (hkB : kB ≠ 0) (hT : T ≠ 0)
    (hBC : 0 < min n m → 0 < (B * Chat).trace)
    (hC : n < m → 0 < Chat.trace) (hB : m < n → 0 < B.trace) :
    HasDerivAt (deriv (finiteFreeEnergy n m kB ε B Chat)) 0 T := by
  let L : ℝ := (min n m : ℝ) * Real.log (B * Chat).trace +
    (Nat.dist n m : ℝ) * if n ≤ m then Real.log Chat.trace else Real.log B.trace
  have hev : deriv (finiteFreeEnergy n m kB ε B Chat) =ᶠ[𝓝 T] fun _ ↦ -kB * L := by
    filter_upwards [isOpen_ne.mem_nhds hT] with t ht
    exact (hasDerivAt_finiteFreeEnergy hkB ht hBC hC hB).deriv
  rw [hev.hasDerivAt_iff]
  exact hasDerivAt_const T (-kB * L)

/-- Canonical average energy `\bar E_{nm}^c = F_{nm}^{tot} - T ∂F_{nm}^{tot}/∂T = n m ε`
(Eq `(593)`). -/
theorem finiteAvgEnergy_eq {n m : ℕ} {kB ε T : ℝ} {B Chat : Matrix (Fin 2) (Fin 2) ℝ}
    (hkB : kB ≠ 0) (hT : T ≠ 0)
    (hBC : 0 < min n m → 0 < (B * Chat).trace)
    (hC : n < m → 0 < Chat.trace) (hB : m < n → 0 < B.trace) :
    finiteFreeEnergy n m kB ε B Chat T - T * deriv (finiteFreeEnergy n m kB ε B Chat) T =
      (n * m : ℝ) * ε := by
  rw [finiteFreeEnergy_eq hkB hT hBC hC hB,
    (hasDerivAt_finiteFreeEnergy hkB hT hBC hC hB).deriv]
  ring

/-- Canonical energy fluctuation `(Δ E_{nm}^c)^2 = -k_B T^3 ∂^2 F_{nm}^{tot}/∂T^2 = 0`
(Eq `(593)`). -/
theorem finiteEnergyFluct_eq {n m : ℕ} {kB ε T : ℝ} {B Chat : Matrix (Fin 2) (Fin 2) ℝ}
    (hkB : kB ≠ 0) (hT : T ≠ 0)
    (hBC : 0 < min n m → 0 < (B * Chat).trace)
    (hC : n < m → 0 < Chat.trace) (hB : m < n → 0 < B.trace) :
    -kB * T ^ 3 * deriv (deriv (finiteFreeEnergy n m kB ε B Chat)) T = 0 := by
  rw [(hasDerivAt_deriv_finiteFreeEnergy hkB hT hBC hC hB).deriv, mul_zero]

/-- Heat capacity `C_{V,nm} = -T ∂F_{nm}^{tot}/∂T` (Eq `(597)`, faithful to the source
expression). -/
theorem finiteHeatCapacity_eq {n m : ℕ} {kB ε T : ℝ} {B Chat : Matrix (Fin 2) (Fin 2) ℝ}
    (hkB : kB ≠ 0) (hT : T ≠ 0)
    (hBC : 0 < min n m → 0 < (B * Chat).trace)
    (hC : n < m → 0 < Chat.trace) (hB : m < n → 0 < B.trace) :
    -T * deriv (finiteFreeEnergy n m kB ε B Chat) T =
      kB * T * ((min n m : ℝ) * Real.log (B * Chat).trace +
        (Nat.dist n m : ℝ) * if n ≤ m then Real.log Chat.trace else Real.log B.trace) := by
  rw [(hasDerivAt_finiteFreeEnergy hkB hT hBC hC hB).deriv]
  ring

/-- Canonical entropy `S_{nm}^c = -∂F_{nm}^{tot}/∂T` (Eq `(604)`). -/
theorem finiteEntropy_eq {n m : ℕ} {kB ε T : ℝ} {B Chat : Matrix (Fin 2) (Fin 2) ℝ}
    (hkB : kB ≠ 0) (hT : T ≠ 0)
    (hBC : 0 < min n m → 0 < (B * Chat).trace)
    (hC : n < m → 0 < Chat.trace) (hB : m < n → 0 < B.trace) :
    -deriv (finiteFreeEnergy n m kB ε B Chat) T =
      kB * ((min n m : ℝ) * Real.log (B * Chat).trace +
        (Nat.dist n m : ℝ) * if n ≤ m then Real.log Chat.trace else Real.log B.trace) := by
  rw [(hasDerivAt_finiteFreeEnergy hkB hT hBC hC hB).deriv]
  ring

end Papers.arxiv_2509_11797
