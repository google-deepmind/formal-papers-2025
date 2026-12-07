module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya, "Random
   Restrictions of Bounded Low Degree Polynomials Are Juntas", lipics-itcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.lipics_itcs_2025_17.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2025_17.Anticoncentration

/-!
# Chebyshev Node Magnitude Bound and the DFKO Noise Lemma

Formalizes Lemma 20 (repaired with absolute values `|p(ρ_j)| ≥ |a₁| / (6 (k + 1))`) and Lemma 21
(full and coordinate-subset-restricted noise lemmas) from Section 5 of `lipics-itcs-2025-17`:

* `chebyshevEvalNode`, `chebyshevEvalNode_mem_Icc`: `k + 1` nodes in `[-1 / 2, 1 / 2]` placed at
  symmetric Chebyshev zeros `±η_j / 2`.
* `lemma20_chebyshev_node_abs`: any real polynomial `p` of degree at most `k` satisfies
  `|p.coeff 1| / (6 (k + 1)) ≤ |p.eval (chebyshevEvalNode k j)|` for some `j`.
* `lemma21_noise_full`, `lemma21_noise_restricted`: full and subset-restricted noise lemmas.
-/

namespace Papers.lipics_itcs_2025_17

open Cslib.BitString Finset Polynomial
open scoped BigOperators

public section

/-! ### Lemma 20: Repaired Chebyshev node magnitude bound -/

section ChebyshevNodes

/-- The `k + 1` evaluation nodes in `[-1 / 2, 1 / 2]` for Lemma 20, placed at `η_j / 2` where
`η_j` are the zeros of `T_{2m}` with `m = (k + 1) / 2` (and `0` for any padding index). -/
@[expose] public noncomputable def chebyshevEvalNode (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  if k = 0 then 0
  else
    let m := (k + 1) / 2
    if j.val < 2 * m then Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi / (2 * (2 * m))) / 2
    else 0

public theorem chebyshevEvalNode_mem_Icc (k : ℕ) (j : Fin (k + 1)) :
    chebyshevEvalNode k j ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  dsimp only [chebyshevEvalNode]
  split_ifs
  · exact ⟨by norm_num, by norm_num⟩
  · suffices |Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi /
        (2 * (2 * ↑((k + 1) / 2)))) / 2| ≤ 1 / 2 by
      have h := abs_le.1 this
      exact ⟨by linarith [h.1], h.2⟩
    rw [abs_div, abs_two]
    linarith [Real.abs_cos_le_one
      ((2 * (j.val : ℝ) + 1) * Real.pi / (2 * (2 * ↑((k + 1) / 2))))]
  · exact ⟨by norm_num, by norm_num⟩

private noncomputable def chebNode (n r : ℕ) : ℝ :=
  Real.cos ((2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))

private theorem chebNode_injOn (n : ℕ) : Set.InjOn (chebNode n) (Finset.range n) :=
  Finset.nodup_map_iff_injOn.1 (Chebyshev.roots_T_real_nodup n)

private theorem chebNode_angle_mem {n r : ℕ} (hr : r < n) :
    Real.pi / (2 * n) ≤ (2 * (r : ℝ) + 1) * Real.pi / (2 * n) ∧
      (2 * (r : ℝ) + 1) * Real.pi / (2 * n) ≤ Real.pi := by
  have hn : (0 : ℝ) < 2 * n := by exact_mod_cast (by omega : 0 < 2 * n)
  have hr' : (2 * r + 1 : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * n)
  exact ⟨(div_le_div_iff_of_pos_right hn).2 (by nlinarith [Real.pi_pos]),
    (div_le_iff₀ hn).2 (by nlinarith [Real.pi_pos])⟩

private theorem chebNode_symm {m r : ℕ} (hr : r < 2 * m) :
    -chebNode (2 * m) r = chebNode (2 * m) (2 * m - 1 - r) := by
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < 2 * (2 * m) := by positivity
  have hcast : ((2 * m - 1 - r : ℕ) : ℝ) = 2 * m - 1 - r := by
    have : r ≤ 2 * m - 1 := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hang :
      (2 * ((2 * m - 1 - r : ℕ) : ℝ) + 1) * Real.pi / (2 * ((2 * m : ℕ) : ℝ)) =
        Real.pi - (2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 * m : ℕ) : ℝ)) := by
    rw [hcast]
    push_cast
    field_simp [hmR.ne']
    ring
  simp only [chebNode, hang, Real.cos_pi_sub]

private theorem chebNode_T_eq (n : ℕ) :
    Chebyshev.T ℝ n = C (2 ^ (n - 1)) * Lagrange.nodal (Finset.range n) (chebNode n) := by
  have hroots : (Chebyshev.T ℝ n).roots = ((Finset.range n).image (chebNode n)).val :=
    Chebyshev.roots_T_real n
  have hcard : Multiset.card (Chebyshev.T ℝ n).roots = (Chebyshev.T ℝ n).natDegree := by
    rw [hroots, Chebyshev.natDegree_T, Finset.card_val,
      Finset.card_image_of_injOn (chebNode_injOn n), Finset.card_range, Int.natAbs_natCast]
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  rw [Chebyshev.leadingCoeff_T, Int.natAbs_natCast, hroots, ← Finset.prod_eq_multiset_prod,
    Finset.prod_image (chebNode_injOn n), Lagrange.nodal]

private theorem abs_eval_deriv_T_mul_sqrt {n r : ℕ} (hr : r < n) :
    |(Polynomial.derivative (Chebyshev.T ℝ n)).eval (chebNode n r)| *
      √(1 - chebNode n r ^ 2) = n := by
  obtain ⟨h₁, h₂⟩ := chebNode_angle_mem hr
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set θ := (2 * (r : ℝ) + 1) * Real.pi / (2 * n) with hθ
  have hθ0 : 0 ≤ θ := (by positivity : 0 ≤ Real.pi / (2 * n)).trans h₁
  rw [chebNode, ← hθ, ← Real.sin_eq_sqrt_one_sub_cos_sq hθ0 h₂,
    ← abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 h₂), ← abs_mul,
    Chebyshev.T_derivative_eq_U, eval_mul, mul_assoc, Chebyshev.U_real_cos]
  have hnθ : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * θ = r * Real.pi + Real.pi / 2 := by
    rw [hθ, Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel]
    field_simp
  rw [hnθ, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, eval_intCast, Int.cast_natCast,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast]

private theorem abs_eval_deriv_basis_zero {m r : ℕ} (hm : 1 ≤ m) (hr : r < 2 * m) :
    |(Polynomial.derivative (Lagrange.basis (Finset.range (2 * m)) (chebNode (2 * m)) r)).eval 0| =
      √(1 - chebNode (2 * m) r ^ 2) / ((2 * m : ℝ) * chebNode (2 * m) r ^ 2) := by
  set n : ℕ := 2 * m
  set v := chebNode n
  set L := Lagrange.basis (Finset.range n) v r
  have hr_mem : r ∈ Finset.range n := Finset.mem_range.2 hr
  have hL_rel : (X - C (v r)) * L = C (Lagrange.nodalWeight (Finset.range n) v r) *
      Lagrange.nodal (Finset.range n) v := by
    dsimp only [L]
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hr_mem, mul_left_comm,
      ← Lagrange.nodal_erase_eq_nodal_div hr_mem, Lagrange.nodal_eq_mul_nodal_erase hr_mem]
  have hT_zero : |(Chebyshev.T ℝ n).eval 0| = 1 := by
    rw [show (0 : ℝ) = Real.cos (Real.pi / 2) from Real.cos_pi_div_two.symm,
      show (Chebyshev.T ℝ n) = Chebyshev.T ℝ (n : ℤ) from rfl, Chebyshev.T_real_cos]
    have harg : ((n : ℤ) : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi := by
      simp [n]; ring
    rw [harg, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]
  have hT'_zero : (Polynomial.derivative (Chebyshev.T ℝ n)).eval 0 = 0 := by
    have hmul : (Polynomial.derivative (Chebyshev.T ℝ n)).eval (Real.cos (Real.pi / 2)) *
        Real.sin (Real.pi / 2) = 0 := by
      rw [Chebyshev.T_derivative_eq_U, eval_mul, eval_intCast, mul_assoc, Chebyshev.U_real_cos]
      have harg : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * (Real.pi / 2) = (m : ℝ) * Real.pi := by
        simp [n]; ring
      rw [harg, Real.sin_nat_mul_pi, mul_zero]
    rwa [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one] at hmul
  have hc2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have hnodal_zero : |(Lagrange.nodal (Finset.range n) v).eval 0| = ((2 : ℝ) ^ (n - 1))⁻¹ := by
    have hTev := congrArg (fun p : ℝ[X] => p.eval 0) (chebNode_T_eq n)
    rw [eval_mul, eval_C] at hTev
    have h1 := congrArg abs hTev
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (n - 1)), hT_zero] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm
  have hnodal'_zero : (Polynomial.derivative (Lagrange.nodal (Finset.range n) v)).eval 0 = 0 := by
    have hTd := congrArg (fun p : ℝ[X] => (Polynomial.derivative p).eval 0) (chebNode_T_eq n)
    rw [derivative_C_mul, eval_mul, eval_C, hT'_zero] at hTd
    exact (mul_eq_zero.1 hTd.symm).resolve_left hc2
  have h_eval0 := congrArg (fun p : ℝ[X] => p.eval 0) hL_rel
  simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub] at h_eval0
  have h_deriv0 := congrArg (fun p : ℝ[X] => (Polynomial.derivative p).eval 0) hL_rel
  rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    derivative_C_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, zero_sub,
    eval_mul, eval_C, hnodal'_zero, mul_zero] at h_deriv0
  have hL0_eq : L.eval 0 = v r * (Polynomial.derivative L).eval 0 := by linarith
  have hw_eq : |Lagrange.nodalWeight (Finset.range n) v r| =
      (2 : ℝ) ^ (n - 1) * √(1 - v r ^ 2) / (n : ℝ) := by
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hr_mem]
    have hTd := congrArg (fun p : ℝ[X] => (Polynomial.derivative p).eval (v r)) (chebNode_T_eq n)
    rw [derivative_C_mul, eval_mul, eval_C] at hTd
    have hsqrt := abs_eval_deriv_T_mul_sqrt hr
    have hTder : |(Polynomial.derivative (Chebyshev.T ℝ n)).eval (v r)| =
        2 ^ (n - 1) * |(Polynomial.derivative (Lagrange.nodal (Finset.range n) v)).eval (v r)| := by
      rw [hTd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (n - 1))]
    rw [hTder] at hsqrt
    have hden_ne :
        |(Polynomial.derivative (Lagrange.nodal (Finset.range n) v)).eval (v r)| ≠ 0 := by
      intro hz
      rw [hz, mul_zero, zero_mul] at hsqrt
      exact absurd hsqrt.symm (by exact_mod_cast (by omega : n ≠ 0))
    rw [abs_inv, eq_div_iff (by exact_mod_cast (by omega : n ≠ 0)),
      inv_mul_eq_iff_eq_mul₀ hden_ne]
    linarith [hsqrt]
  have hv_ne : v r ≠ 0 := by
    intro hv0
    have hw_ne := Lagrange.nodalWeight_ne_zero (chebNode_injOn n) hr_mem
    have : -v r * L.eval 0 = 0 := by rw [hv0, neg_zero, zero_mul]
    rw [h_eval0] at this
    have hnz : Lagrange.nodalWeight (Finset.range n) v r *
        (Lagrange.nodal (Finset.range n) v).eval 0 ≠ 0 := by
      refine mul_ne_zero hw_ne ?_
      intro h0
      rw [h0, abs_zero] at hnodal_zero
      exact absurd hnodal_zero.symm (by positivity)
    exact hnz this
  have h1 : |v r| * |L.eval 0| =
      ((2 : ℝ) ^ (n - 1) * √(1 - v r ^ 2) / (n : ℝ)) * ((2 : ℝ) ^ (n - 1))⁻¹ := by
    have ha := congrArg abs h_eval0
    rw [abs_mul, abs_neg, abs_mul, hnodal_zero, hw_eq] at ha
    exact ha
  have h2 : |L.eval 0| = |v r| * |(Polynomial.derivative L).eval 0| := by
    have hb := congrArg abs hL0_eq
    rw [abs_mul] at hb
    exact hb
  have hmul : (v r ^ 2) * |(Polynomial.derivative L).eval 0| = √(1 - v r ^ 2) / (n : ℝ) := by
    have h1' : (v r ^ 2) * |(Polynomial.derivative L).eval 0| =
        ((2 : ℝ) ^ (n - 1) * √(1 - v r ^ 2) / (n : ℝ)) * ((2 : ℝ) ^ (n - 1))⁻¹ := by
      calc (v r ^ 2) * |(Polynomial.derivative L).eval 0|
          = |v r| * (|v r| * |(Polynomial.derivative L).eval 0|) := by
              rw [← mul_assoc, ← sq, sq_abs]
        _ = |v r| * |L.eval 0| := by rw [h2]
        _ = ((2 : ℝ) ^ (n - 1) * √(1 - v r ^ 2) / (n : ℝ)) * ((2 : ℝ) ^ (n - 1))⁻¹ := h1
    rw [h1']
    field_simp [hc2]
  rw [eq_div_iff (by positivity)]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hmul' : (v r ^ 2 * |(Polynomial.derivative L).eval 0|) * (n : ℝ) = √(1 - v r ^ 2) :=
    (eq_div_iff hn_ne).1 hmul
  have hn_cast : (n : ℝ) = 2 * (m : ℝ) := by simp [n]
  rw [hn_cast] at hmul'
  linarith

private theorem sum_inv_odd_sq_le_succ (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), (1 : ℝ) / (2 * (r : ℝ) + 1) ^ 2 ≤
      3 / 2 - 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep : (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) - 1 / (2 * ((m + 2 : ℕ) : ℝ) + 1) := by
        have hm1 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        have hm2 : (0 : ℝ) < 2 * ((m + 2 : ℕ) : ℝ) + 1 := by positivity
        rw [le_sub_iff_add_le, div_add_div _ _ (pow_ne_zero 2 hm1.ne') hm2.ne',
          div_le_div_iff₀ (by positivity) hm1]
        have hm_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hdiff :
            1 * ((2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 * ((m + 2 : ℕ) : ℝ) + 1)) -
              (1 * (2 * ((m + 2 : ℕ) : ℝ) + 1) + (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 * 1) *
                (2 * ((m + 1 : ℕ) : ℝ) + 1) =
              (2 * ((m + 1 : ℕ) : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) - 1) := by
          push_cast; ring
        nlinarith [hdiff]
      linarith

private theorem sum_inv_odd_sq_le (m : ℕ) :
    ∑ r ∈ Finset.range m, (1 : ℝ) / (2 * (r : ℝ) + 1) ^ 2 ≤ 3 / 2 - 1 / (2 * (m : ℝ) + 1) := by
  cases m with
  | zero => norm_num
  | succ m => exact sum_inv_odd_sq_le_succ m

private theorem sum_abs_deriv_basis_chebNode_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.range (2 * m),
        |(Polynomial.derivative (Lagrange.basis (Finset.range (2 * m)) (chebNode (2 * m)) r)).eval
          0| ≤
      3 * ((2 * m : ℕ) : ℝ) := by
  set n : ℕ := 2 * m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hterm (j : ℕ) (hj : j < m) :
      |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) j)).eval 0| ≤
        (n : ℝ) / (2 * ((m - 1 - j : ℕ) : ℝ) + 1) ^ 2 := by
    have hj_n : j < n := by omega
    rw [abs_eval_deriv_basis_zero hm hj_n]
    set r : ℕ := m - 1 - j
    have hr : r < m := by omega
    have hjr : j + r + 1 = m := by omega
    have hθ : (2 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) =
        Real.pi / 2 - (2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) := by
      have hmn : (m : ℝ) = j + r + 1 := by exact_mod_cast hjr.symm
      have hnR : (n : ℝ) = 2 * m := by push_cast [n]; ring
      rw [hnR, hmn]
      field_simp
      ring
    set α : ℝ := (2 * (r : ℝ) + 1) * Real.pi / (2 * (n : ℝ))
    have hα0 : 0 ≤ α := by positivity
    have hα_hi : α ≤ Real.pi / 2 := by
      have hr2 : (2 * r + 1 : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * m)
      have hnR : (n : ℝ) = 2 * m := by push_cast [n]; ring
      dsimp only [α]
      rw [hnR, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hv_sin : chebNode n j = Real.sin α := by
      rw [chebNode, hθ, Real.cos_pi_div_two_sub]
    have hsqrt_cos : √(1 - chebNode n j ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      nlinarith [sq_nonneg (chebNode n j)]
    have hsin_lo : (2 * (r : ℝ) + 1) / (n : ℝ) ≤ Real.sin α := by
      calc (2 * (r : ℝ) + 1) / (n : ℝ)
          = 2 / Real.pi * α := by
            dsimp only [α]
            field_simp [Real.pi_pos.ne']
        _ ≤ Real.sin α := Real.mul_le_sin hα0 hα_hi
    have hden_lo : (2 * (r : ℝ) + 1) ^ 2 / (n : ℝ) ≤ (n : ℝ) * chebNode n j ^ 2 := by
      have hsq : ((2 * (r : ℝ) + 1) / (n : ℝ)) ^ 2 ≤ chebNode n j ^ 2 := by
        rw [hv_sin]
        exact pow_le_pow_left₀ (by positivity) hsin_lo 2
      rw [div_pow] at hsq
      calc (2 * (r : ℝ) + 1) ^ 2 / (n : ℝ)
          = (n : ℝ) * ((2 * (r : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']
        _ ≤ (n : ℝ) * chebNode n j ^ 2 := mul_le_mul_of_nonneg_left hsq hn_pos.le
    have hn_eq_2m : (2 * (m : ℝ)) = (n : ℝ) := by simp [n]
    have hn_def : 2 * m = n := rfl
    rw [hn_def, hn_eq_2m]
    calc √(1 - chebNode n j ^ 2) / ((n : ℝ) * chebNode n j ^ 2)
        ≤ 1 / ((n : ℝ) * chebNode n j ^ 2) := by
          gcongr
      _ ≤ 1 / ((2 * (r : ℝ) + 1) ^ 2 / (n : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          push_cast [n] at hden_lo ⊢
          exact hden_lo
      _ = (n : ℝ) / (2 * (r : ℝ) + 1) ^ 2 := by rw [one_div_div]
  have hsymm_term (j : ℕ) (hj : j < m) :
      |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) (n - 1 - j))).eval 0| =
        |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) j)).eval 0| := by
    have hj_n : j < n := by omega
    have hj'_n : n - 1 - j < n := by omega
    rw [abs_eval_deriv_basis_zero hm hj_n, abs_eval_deriv_basis_zero hm hj'_n]
    have hsym := chebNode_symm (m := m) (r := j) hj_n
    simp only [n] at hsym ⊢
    rw [← hsym, neg_sq]
  have hsplit_sum :
      ∑ j ∈ Finset.range n,
          |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) j)).eval 0| =
        2 * ∑ j ∈ Finset.range m,
          |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) j)).eval 0| := by
    have hn_eq : Finset.range n = Finset.range m ∪ (Finset.range m).image (fun j => n - 1 - j) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hk
        by_cases hkm : k < m
        · exact Or.inl hkm
        · exact Or.inr ⟨n - 1 - k, by omega, by omega⟩
      · rintro (hk | ⟨j, hj, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range m) ((Finset.range m).image (fun j => n - 1 - j)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range] at hk1
      rcases Finset.mem_image.1 hk2 with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      omega
    have hsum_union (g : ℕ → ℝ) :
        ∑ j ∈ Finset.range n, g j =
          (∑ j ∈ Finset.range m, g j) + ∑ j ∈ Finset.range m, g (n - 1 - j) := by
      rw [hn_eq, Finset.sum_union hdisj, Finset.sum_image fun a ha b hb h => by
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        omega]
    rw [hsum_union]
    have himg :
        ∑ j ∈ Finset.range m,
            |(Polynomial.derivative
              (Lagrange.basis (Finset.range n) (chebNode n) (n - 1 - j))).eval 0| =
          ∑ j ∈ Finset.range m,
            |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) j)).eval 0| :=
      Finset.sum_congr rfl fun j hj => hsymm_term j (Finset.mem_range.1 hj)
    rw [himg, two_mul]
  have hhalf_sum :
      ∑ j ∈ Finset.range m,
          |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) j)).eval 0| ≤
        (n : ℝ) * (3 / 2) := by
    calc ∑ j ∈ Finset.range m,
            |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) j)).eval 0|
        ≤ ∑ j ∈ Finset.range m, (n : ℝ) / (2 * ((m - 1 - j : ℕ) : ℝ) + 1) ^ 2 :=
          Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range.1 hj)
      _ = ∑ r ∈ Finset.range m, (n : ℝ) / (2 * (r : ℝ) + 1) ^ 2 := by
          refine Finset.sum_bij (fun j _ => m - 1 - j) (fun j hj => ?_) (fun a ha b hb h => ?_)
            (fun r hr => ⟨m - 1 - r, ?_, ?_⟩) (fun _ _ => rfl)
          · simp only [Finset.mem_range] at hj ⊢; omega
          · simp only [Finset.mem_range] at ha hb; omega
          · simp only [Finset.mem_range] at hr ⊢; omega
          · simp only [Finset.mem_range] at hr; omega
      _ = (n : ℝ) * ∑ r ∈ Finset.range m, (1 : ℝ) / (2 * (r : ℝ) + 1) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ (n : ℝ) * (3 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
          exact (sum_inv_odd_sq_le m).trans (by
            have : (0 : ℝ) ≤ 1 / (2 * (m : ℝ) + 1) := by positivity
            linarith)
  calc ∑ j ∈ Finset.range n,
          |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) j)).eval 0|
      = 2 * ∑ j ∈ Finset.range m,
          |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) j)).eval 0| :=
        hsplit_sum
    _ ≤ 2 * ((n : ℝ) * (3 / 2)) := mul_le_mul_of_nonneg_left hhalf_sum zero_le_two
    _ = 3 * (n : ℝ) := by ring

/-- **Lemma 20 (repaired with `|·|`)**: for every `k : ℕ` and every polynomial `p : ℝ[X]` of
degree at most `k`, there exists `j : Fin (k + 1)` such that
`|p.coeff 1| / (6 (k + 1)) ≤ |p.eval (chebyshevEvalNode k j)|`. -/
public theorem lemma20_chebyshev_node_abs (k : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ k) :
    ∃ j : Fin (k + 1), |p.coeff 1| / (6 * ((k + 1 : ℕ) : ℝ)) ≤
      |p.eval (chebyshevEvalNode k j)| := by
  by_cases hk0 : k = 0
  · subst hk0
    have hp1 : p.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [hp1]
  let m : ℕ := (k + 1) / 2
  have hm_pos : 1 ≤ m := by omega
  let n : ℕ := 2 * m
  have hn_le : n ≤ k + 1 := by omega
  let q : ℝ[X] := (1 / 2 : ℝ) • (p.comp (C (1 / 2) * X) - p.comp (C (-1 / 2) * X))
  have hq_exp :
      q = ∑ j ∈ Finset.range n,
        C (p.coeff j * ((1 / 2 : ℝ) ^ j - (-1 / 2 : ℝ) ^ j) / 2) * X ^ j := by
    have hp_sum : p = ∑ j ∈ Finset.range (k + 1), C (p.coeff j) * X ^ j := by
      calc p = ∑ j ∈ Finset.range (k + 1), Polynomial.monomial j (p.coeff j) :=
            Polynomial.as_sum_range' p (k + 1) (by omega)
        _ = ∑ j ∈ Finset.range (k + 1), C (p.coeff j) * X ^ j :=
            Finset.sum_congr rfl fun j _ => Polynomial.C_mul_X_pow_eq_monomial.symm
    have hcomp (a : ℝ) :
        p.comp (C a * X) = ∑ j ∈ Finset.range (k + 1), C (p.coeff j * a ^ j) * X ^ j := by
      conv_lhs => rw [hp_sum]
      simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
        ← C_mul, ← mul_assoc]
    have hq_full :
        q = ∑ j ∈ Finset.range (k + 1),
          C (p.coeff j * ((1 / 2 : ℝ) ^ j - (-1 / 2 : ℝ) ^ j) / 2) * X ^ j := by
      dsimp only [q]
      rw [hcomp, hcomp, ← Finset.sum_sub_distrib, smul_eq_C_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_mul, ← C_sub, ← mul_assoc, ← C_mul]
      congr 2
      ring
    rw [hq_full]
    by_cases hkn : k + 1 = n
    · rw [hkn]
    · have hk_even : k = n := by omega
      rw [hk_even, Finset.sum_range_succ]
      have heven : ((-1 / 2 : ℝ) ^ (2 * m)) = (1 / 2 : ℝ) ^ (2 * m) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, pow_mul, neg_sq, ← pow_mul]
      simp [n, heven]
  have hq_deg : q.degree < #(Finset.range n) := by
    have hnat : q.natDegree < n := by
      have hle : q.natDegree ≤ n - 1 := by
        rw [hq_exp]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        have hj_lt : j < n := Finset.mem_range.1 hj
        exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le j).trans (by omega))
      omega
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 hnat)
  have hq_coeff1 : q.coeff 1 = p.coeff 1 / 2 := by
    rw [hq_exp, finsetSum_coeff,
      Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 (by omega))]
    · simp only [coeff_C_mul_X_pow, ↓reduceIte]
      ring
    · intro j _ hne
      simp [hne.symm]
  have hq_interp :
      q = ∑ r ∈ Finset.range n,
        C (q.eval (chebNode n r)) * Lagrange.basis (Finset.range n) (chebNode n) r := by
    have h := Lagrange.eq_interpolate (f := q) (chebNode_injOn n) hq_deg
    simpa only [Lagrange.interpolate_apply, smul_eq_C_mul, mul_comm (C _)] using h
  have hq_deriv :
      q.coeff 1 = ∑ r ∈ Finset.range n,
        q.eval (chebNode n r) *
          (Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) r)).eval 0 := by
    have h1 : q.coeff 1 = (Polynomial.derivative q).eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    rw [h1]
    conv_lhs => rw [hq_interp]
    simp only [derivative_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C]
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1)))
    (fun j => |p.eval (chebyshevEvalNode k j)|) Finset.univ_nonempty
  set M : ℝ := |p.eval (chebyshevEvalNode k j₀)|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hq_bound (r : ℕ) (hr : r < n) : |q.eval (chebNode n r)| ≤ M := by
    have hqr :
        q.eval (chebNode n r) =
          (p.eval (chebNode n r / 2) - p.eval (-(chebNode n r / 2))) / 2 := by
      simp only [q, eval_smul, smul_eq_mul, eval_sub, eval_comp, eval_mul, eval_C, eval_X]
      rw [show (1 / 2 : ℝ) * chebNode n r = chebNode n r / 2 by ring,
        show (-1 / 2 : ℝ) * chebNode n r = -(chebNode n r / 2) by ring]
      ring
    have hj1_val : chebNode n r / 2 = chebyshevEvalNode k ⟨r, by omega⟩ := by
      have hlt : r < 2 * ((k + 1) / 2) := by simpa [n, m] using hr
      simp only [chebyshevEvalNode, hk0, ↓reduceIte, hlt, chebNode, n, m]
      push_cast; rfl
    have hj2_val : -(chebNode n r / 2) = chebyshevEvalNode k ⟨n - 1 - r, by omega⟩ := by
      have hsym := chebNode_symm (m := m) (r := r) hr
      have h1 : -(chebNode n r / 2) = chebNode n (n - 1 - r) / 2 := by
        simp only [n] at hsym ⊢
        linarith
      rw [h1]
      have hlt : n - 1 - r < 2 * ((k + 1) / 2) := by dsimp only [n, m] at hr ⊢; omega
      simp only [chebyshevEvalNode, hk0, ↓reduceIte, hlt, chebNode, n, m]
      push_cast; rfl
    rw [hqr, hj2_val, hj1_val, abs_div, abs_two]
    have htri := abs_sub (p.eval (chebyshevEvalNode k ⟨r, by omega⟩))
      (p.eval (chebyshevEvalNode k ⟨n - 1 - r, by omega⟩))
    have hm1 := hj₀ ⟨r, by omega⟩ (Finset.mem_univ _)
    have hm2 := hj₀ ⟨n - 1 - r, by omega⟩ (Finset.mem_univ _)
    linarith
  have hsum_abs := sum_abs_deriv_basis_chebNode_le (m := m) hm_pos
  have habs_coeff : |p.coeff 1| / 2 ≤ M * (3 * ((k + 1 : ℕ) : ℝ)) := by
    calc |p.coeff 1| / 2
        = |q.coeff 1| := by rw [hq_coeff1, abs_div, abs_two]
      _ = |∑ r ∈ Finset.range n,
            q.eval (chebNode n r) *
              (Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) r)).eval 0| := by
          rw [hq_deriv]
      _ ≤ ∑ r ∈ Finset.range n,
            |q.eval (chebNode n r)| *
              |(Polynomial.derivative
                (Lagrange.basis (Finset.range n) (chebNode n) r)).eval 0| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ => ?_)
          rw [abs_mul]
      _ ≤ ∑ r ∈ Finset.range n,
            M * |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) r)).eval 0| :=
          Finset.sum_le_sum fun r hr =>
            mul_le_mul_of_nonneg_right (hq_bound r (Finset.mem_range.1 hr)) (abs_nonneg _)
      _ = M * ∑ r ∈ Finset.range n,
            |(Polynomial.derivative (Lagrange.basis (Finset.range n) (chebNode n) r)).eval 0| := by
          rw [Finset.mul_sum]
      _ ≤ M * (3 * (n : ℝ)) := mul_le_mul_of_nonneg_left hsum_abs hM_nn
      _ ≤ M * (3 * ((k + 1 : ℕ) : ℝ)) := by gcongr
  refine ⟨j₀, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

end ChebyshevNodes

/-! ### Lemma 21: The DFKO Noise Lemma (full and restricted forms) -/

section DFKOApplications

/-- **Lemma 21 (full-cube form)**: if `f : (ι → Bool) → ℝ` has degree at most `k` and its linear
part satisfies `γ ≤ |∑ i, f̂({i}) x₀(i)|`, then sampling `j ~ Uniform(Fin (k + 1))` and
`z ~ N_{chebyshevEvalNode k j}(x₀)` yields `|f(z) - f(x₀)| ≥ γ / (6 (k + 1))` with probability
at least `1 / ((k + 1) * 100 ^ k)`. -/
public theorem lemma21_noise_full {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k) (x₀ : ι → Bool) {γ : ℝ}
    (hlin : γ ≤ |∑ i : ι, fourierCoeff f {i} * signVal (x₀ i)|) :
    (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * 100 ^ k) ≤
      (Finset.univ : Finset (Fin (k + 1))).expect fun j =>
        bernoulliAverage ((1 - chebyshevEvalNode k j) / 2) fun P =>
          if γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ |f (x₀ + P) - f x₀| then 1 else 0 := by
  let a (m : ℕ) : ℝ := ∑ S with #S = m, fourierCoeff f S * chi ℝ S x₀
  let p : ℝ[X] :=
    C (a 0 - f x₀) + ∑ m ∈ (Finset.range (k + 1)).erase 0, C (a m) * X ^ m
  have hp_deg : p.natDegree ≤ k := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hm_le : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_erase.1 hm).2)
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le m).trans hm_le)
  have hp_eval (ρ : ℝ) : p.eval ρ = noiseOp ρ f x₀ - f x₀ := by
    rw [noiseOp_eq_sum]
    have hcoeff_sum :
        (∑ S : Finset ι, ρ ^ #S * fourierCoeff f S * chi ℝ S x₀) =
          ∑ m ∈ Finset.range (k + 1), a m * ρ ^ m := by
      have hfilt :
          (∑ S : Finset ι, ρ ^ #S * fourierCoeff f S * chi ℝ S x₀) =
            ∑ S with #S ≤ k, ρ ^ #S * fourierCoeff f S * chi ℝ S x₀ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hSd : #S ≤ k
        · simp [hSd]
        · simp [hSd, fourierCoeff_eq_zero_of_mem_lowDegree hf (not_le.1 hSd)]
      rw [hfilt]
      symm
      calc ∑ m ∈ Finset.range (k + 1), a m * ρ ^ m
          = ∑ m ∈ Finset.range (k + 1),
              ∑ S with #S = m, ρ ^ #S * fourierCoeff f S * chi ℝ S x₀ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [(Finset.mem_filter.1 hS).2]
            ring
        _ = ∑ S with #S ≤ k, ρ ^ #S * fourierCoeff f S * chi ℝ S x₀ := by
            simp only [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hSd : #S ≤ k
            · simp only [hSd, ↓reduceIte]
              rw [Finset.sum_eq_single_of_mem #S (Finset.mem_range.2 (Nat.lt_succ_of_le hSd))]
              · simp
              · intro m _ hmne; simp [hmne.symm]
            · simp only [hSd, ↓reduceIte]
              refine Finset.sum_eq_zero fun m hm => ?_
              have hne : #S ≠ m := fun h => hSd (h ▸ Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
              simp [hne]
    rw [hcoeff_sum, ← Finset.add_sum_erase (Finset.range (k + 1)) (fun m => a m * ρ ^ m)
      (Finset.mem_range.2 (Nat.succ_pos k))]
    simp only [p, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X, pow_zero, mul_one]
    ring
  have hp_coeff1 : p.coeff 1 = ∑ i : ι, fourierCoeff f {i} * signVal (x₀ i) := by
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : p.coeff 1 = 0 := by
        simp [p]
      have hsum0 : ∑ i : ι, fourierCoeff f {i} * signVal (x₀ i) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [fourierCoeff_eq_zero_of_mem_lowDegree hf (by simp), zero_mul]
      rw [h0, hsum0]
    · have hk1 : 1 ∈ (Finset.range (k + 1)).erase 0 :=
        Finset.mem_erase.2 ⟨one_ne_zero, Finset.mem_range.2 (by omega)⟩
      have hc : p.coeff 1 = a 1 := by
        simp only [p, coeff_add, coeff_C, one_ne_zero, ↓reduceIte, zero_add, finsetSum_coeff]
        rw [Finset.sum_eq_single_of_mem 1 hk1]
        · simp
        · intro m _ hne
          simp [hne.symm]
      rw [hc]
      symm
      refine Finset.sum_nbij (fun i => ({i} : Finset ι)) (fun _ _ => by simp)
        (fun _ _ _ _ h => Finset.singleton_injective h) (fun S hS => ?_) fun i _ => by
        rw [chi_singleton]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hS).2
      exact ⟨i, Finset.mem_univ i, hi.symm⟩
  obtain ⟨j₀, hj₀⟩ := lemma20_chebyshev_node_abs k p hp_deg
  set ρ := chebyshevEvalNode k j₀
  have hρ_mem := chebyshevEvalNode_mem_Icc k j₀
  have hj₀_ge : γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ |p.eval ρ| := by
    have h1 : γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ |p.coeff 1| / (6 * ((k + 1 : ℕ) : ℝ)) := by
      gcongr
      exact hp_coeff1 ▸ hlin
    exact h1.trans hj₀
  have hprob_j₀ :
      (1 : ℝ) / 100 ^ k ≤
        bernoulliAverage ((1 - ρ) / 2) fun P =>
          if γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ |f (x₀ + P) - f x₀| then 1 else 0 := by
    by_cases hsign : 0 ≤ p.eval ρ
    · have hmu : noiseOp ρ f x₀ - f x₀ = p.eval ρ := (hp_eval ρ).symm
      have h19 := lemma19_dfko_noise hf hρ_mem.1 hρ_mem.2 x₀ hsign hmu
      refine h19.trans (bernoulliAverage_mono (by linarith [hρ_mem.2])
        (by linarith [hρ_mem.1]) fun P => ?_)
      rw [abs_of_nonneg hsign] at hj₀_ge
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        exact h2 (hj₀_ge.trans (h1.trans (le_abs_self _)))
      · norm_num
      · exact le_rfl
    · have hlt : p.eval ρ < 0 := lt_of_not_ge hsign
      have hmu : noiseOp ρ (-f) x₀ - (-f) x₀ = -p.eval ρ := by
        have hneg : noiseOp ρ (-f) x₀ = -noiseOp ρ f x₀ := by
          have hfn : (fun P => (-f) (x₀ + P)) = fun P => (-1 : ℝ) * f (x₀ + P) := by
            funext P
            simp
          rw [noiseOp, noiseOp, hfn, bernoulliAverage_const_mul]
          ring
        rw [hneg]
        have hsub : -noiseOp ρ f x₀ - (-f) x₀ = -(noiseOp ρ f x₀ - f x₀) := by
          simp
          ring
        rw [hsub, hp_eval ρ]
      have h19 := lemma19_dfko_noise (Submodule.neg_mem _ hf) hρ_mem.1 hρ_mem.2 x₀
        (neg_pos.2 hlt).le hmu
      refine h19.trans (bernoulliAverage_mono (by linarith [hρ_mem.2])
        (by linarith [hρ_mem.1]) fun P => ?_)
      rw [abs_of_neg hlt] at hj₀_ge
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hdiff : γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ -(f (x₀ + P) - f x₀) := by
          have : (-f) (x₀ + P) - (-f) x₀ = -(f (x₀ + P) - f x₀) := by simp; ring
          linarith
        exact h2 (hdiff.trans (neg_le_abs _))
      · norm_num
      · exact le_rfl
  have hnonneg (j : Fin (k + 1)) :
      0 ≤ bernoulliAverage ((1 - chebyshevEvalNode k j) / 2) fun P =>
        if γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ |f (x₀ + P) - f x₀| then (1 : ℝ) else 0 := by
    have hmem := chebyshevEvalNode_mem_Icc k j
    simpa [bernoulliAverage_const] using bernoulliAverage_mono (by linarith [hmem.2])
      (by linarith [hmem.1]) (f := fun _ => (0 : ℝ))
      (g := fun P => if γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ |f (x₀ + P) - f x₀| then 1 else 0)
      (fun _ => by split_ifs <;> norm_num)
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
  have hsum_ge :
      (1 : ℝ) / 100 ^ k ≤
        ∑ j : Fin (k + 1), bernoulliAverage ((1 - chebyshevEvalNode k j) / 2) fun P =>
          if γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ |f (x₀ + P) - f x₀| then 1 else 0 :=
    hprob_j₀.trans (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ j₀))
  calc (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * 100 ^ k)
      = ((1 : ℝ) / 100 ^ k) / ((k + 1 : ℕ) : ℝ) := by ring
    _ ≤ (∑ j : Fin (k + 1), bernoulliAverage ((1 - chebyshevEvalNode k j) / 2) fun P =>
          if γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ |f (x₀ + P) - f x₀| then 1 else 0) /
          ((k + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hsum_ge (by positivity)

/-- **Lemma 21 (subset-restricted form, Remark 22)**: restricting `f` to a subset `S : Finset ι`
by fixing coordinates outside `S` to `x₀`, flipping coordinates only in `S` via
`S.piecewise (x₀ + P) x₀` ensures the sampled point agrees with `x₀` outside `S` while satisfying
the same noise lower bound for `γ ≤ |∑ i ∈ S, (f_S)̂({i}) x₀(i)|`. -/
public theorem lemma21_noise_restricted {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι k) (S : Finset ι) (x₀ : ι → Bool) {γ : ℝ}
    (hlin : γ ≤ |∑ i ∈ S, fourierCoeff (restrictFun f S x₀) {i} * signVal (x₀ i)|) :
    (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * 100 ^ k) ≤
      (Finset.univ : Finset (Fin (k + 1))).expect fun j =>
        bernoulliAverage ((1 - chebyshevEvalNode k j) / 2) fun P =>
          if γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ |f (S.piecewise (x₀ + P) x₀) - f x₀| then 1 else 0 := by
  let g : (ι → Bool) → ℝ := restrictFun f S x₀
  have hg_deg : g ∈ lowDegree ℝ ι k := restrictFun_mem_lowDegree hf S x₀
  have hlin' : γ ≤ |∑ i : ι, fourierCoeff g {i} * signVal (x₀ i)| := by
    refine hlin.trans_eq (congrArg abs ?_)
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => ?_
    rw [fourierCoeff_restrictFun_eq_zero_of_not_subset f S x₀
        (fun h => hiS (h (Finset.mem_singleton_self i))),
      zero_mul]
  have hfull := lemma21_noise_full hg_deg x₀ hlin'
  have heq :
      (fun j => bernoulliAverage ((1 - chebyshevEvalNode k j) / 2) fun P =>
        if γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ |g (x₀ + P) - g x₀| then (1 : ℝ) else 0) =
      fun j => bernoulliAverage ((1 - chebyshevEvalNode k j) / 2) fun P =>
        if γ / (6 * ((k + 1 : ℕ) : ℝ)) ≤ |f (S.piecewise (x₀ + P) x₀) - f x₀| then 1 else 0 := by
    funext j
    congr 1
    funext P
    have hg1 : g (x₀ + P) = f (S.piecewise (x₀ + P) x₀) := restrictFun_apply f S x₀ (x₀ + P)
    have hg0 : g x₀ = f x₀ := by
      change restrictFun f S x₀ x₀ = f x₀
      rw [restrictFun_apply, show S.piecewise x₀ x₀ = x₀ from funext fun i => by
        by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi]]
    rw [hg1, hg0]
  rwa [← heq]

end DFKOApplications

end

end Papers.lipics_itcs_2025_17

