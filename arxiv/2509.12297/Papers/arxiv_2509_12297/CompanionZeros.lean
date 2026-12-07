module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.WindowCurvature

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Companion Zeros of the Original Prime Indicator $\mathfrak{F}(x, q)$

Formalizes the quantitative companion-zero displacement law, conditional uniqueness criterion, and
Newton refinement for the original indicator $\mathfrak{F}(x, q)$ from Section 4.5
(`sec:companions-F`) and Appendix E (`app:real-zero-original`, `sec:companion-displacement`) of
`arXiv:2509.12297v1` (`fejer_kernel_lift.tex`).

## Main declarations

* `exists_companion_zero_asymp` (`prop:disp-asymp`): asymptotic displacement law
  $\Delta_p(q) = \frac{\log q}{K(q, p)} q^{-p} (1 + O(q^{-p}))$.
* `exists_companion_zero_bounds` (`cor:disp-bounds`): uniform exponential fall-off
  $\frac{\log q}{c_2} q^{-p} \le \Delta_p(q) \le \frac{\log q}{c_1} q^{-p}$.
* `UniquenessCompanionConjecture` (`conj:uniqueness-companion`),
  `unique_left_companion_zero_of_conditions` (`thm:uniq-companion-F`), and the concrete
  joint-consistency witness `uniqCompanionConditions_witness` at $q = 100, p = 5, \alpha = 1/100$.
* `curvatureTrunc`, `dispZero`, `newtonStep`, `newtonStep_eq_self_of_eq_zero`,
  `curvatureTrunc_pos`, `dispZero_pos`, `tendsto_curvatureTrunc`, `tendsto_dispZero` (`rem:newton`).

## Source correspondence (`arXiv:2509.12297v1`)

* Section 4.5 (`sec:companions-F`: `prop:disp-asymp`, `conj:uniqueness-companion`, `rem:newton`).
* Appendix E (`app:real-zero-original`, `sec:companion-displacement`: `cor:disp-bounds`,
  `thm:uniq-companion-F`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set
open scoped Topology

/-! ### Asymptotic Displacement Law (`prop:disp-asymp`) & Fall-off (`cor:disp-bounds`) -/

private lemma abs_iteratedDeriv_three_rawSumReal_le {q : ℝ} (hq : 1 < q) (t : ℝ) :
    |iteratedDeriv 3 (rawSumReal q) t| ≤ 8 * π ^ 3 / (q * (q - 1)) := by
  rw [iteratedDeriv_rawSumReal_eq_tsum hq 3 t]
  have hq0 : 0 ≤ q := by linarith
  have hnorm_sum : Summable (fun i : ℕ ↦ ‖if i < 2 then (0 : ℝ) else
      q ^ (-(i : ℝ)) * iteratedDeriv 3 (fun s ↦ phiReal s i) t‖) := by
    refine (summable_T3_term hq t).congr fun i ↦ ?_
    split_ifs <;> [simp; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq0 _)]]
  calc |∑' i : ℕ, if i < 2 then 0 else q ^ (-(i : ℝ)) * iteratedDeriv 3 (fun s ↦ phiReal s i) t|
    _ ≤ ∑' i : ℕ, if i < 2 then 0 else
          q ^ (-(i : ℝ)) * |iteratedDeriv 3 (fun s ↦ phiReal s i) t| := by
          refine (norm_tsum_le_tsum_norm hnorm_sum).trans_eq (tsum_congr fun i ↦ ?_)
          split_ifs <;>
            [simp; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq0 _)]]
    _ ≤ (8 * π ^ 3) * (1 / (q * (q - 1))) := tsum_T3_term_le hq t
    _ = 8 * π ^ 3 / (q * (q - 1)) := by ring

private lemma taylor2_sub_rpow_bound {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    let M : ℝ := (8 * π ^ 3 / (q * (q - 1)) + (Real.log q) ^ 3) / 6
    ∀ ε : ℝ, -1 / 2 ≤ ε → ε < 0 →
      |(rawSumReal q ((p : ℝ) + ε) - q ^ (-((p : ℝ) + ε))) -
        (Real.log q * q ^ (-(p : ℝ)) * ε + curvatureK q p * ε ^ 2)| ≤ M * |ε| ^ 3 := by
  intro M ε _ hε_hi
  let H : ℝ → ℝ := fun x ↦ rawSumReal q x - q ^ (-x)
  change |H ((p : ℝ) + ε) - _| ≤ _
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hH_cd : ContDiff ℝ 3 H := by
    have hexp : ContDiff ℝ 3 (fun t : ℝ ↦ q ^ (-t)) := by
      have h : (fun t : ℝ ↦ q ^ (-t)) = fun t ↦ Real.exp (-Real.log q * t) := by
        ext t; rw [Real.rpow_def_of_pos hq0]; ring_nf
      rw [h]; exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact (contDiff_rawSumReal hq (n := (3 : ℕ))).sub hexp
  have hH_val : H (p : ℝ) = 0 := by
    have hpz := primeIndicatorReal_eq_zero_of_prime hq hp
    rw [primeIndicatorReal_def] at hpz
    exact (mul_eq_zero.mp hpz).resolve_left (mul_ne_zero hq1.ne' hq0.ne')
  have hfn : primeIndicatorReal q = fun t ↦ (q - 1) * q * H t := funext (primeIndicatorReal_def q)
  have hH_d1 : deriv H (p : ℝ) = Real.log q * q ^ (-(p : ℝ)) := by
    have hprime := deriv_primeIndicatorReal_intCast hq (p : ℤ)
    rw [hfn, deriv_const_mul _ (hH_cd.differentiable (by decide) _)] at hprime
    exact mul_left_cancel₀ (mul_ne_zero hq1.ne' hq0.ne') (by simpa [mul_assoc] using hprime)
  have hH_d2 : iteratedDeriv 2 H (p : ℝ) = 2 * curvatureK q p := by
    have hid := iteratedDeriv_two_primeIndicatorReal_eq_curvatureK hq p
    rw [hfn, iteratedDeriv_const_mul_field] at hid
    exact mul_left_cancel₀ (mul_ne_zero hq1.ne' hq0.ne') (by linarith [hid])
  have hxne : (p : ℝ) ≠ (p : ℝ) + ε := fun h ↦ hε_hi.ne (by linarith)
  obtain ⟨x', hx', hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hxne hH_cd.contDiffOn
  have htw : taylorWithinEval H 2 (Set.uIcc (p : ℝ) ((p : ℝ) + ε)) (p : ℝ) ((p : ℝ) + ε) =
      Real.log q * q ^ (-(p : ℝ)) * ε + curvatureK q p * ε ^ 2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hu := uniqueDiffOn_uIcc hxne
    have hp_mem : (p : ℝ) ∈ Set.uIcc (p : ℝ) ((p : ℝ) + ε) := Set.left_mem_uIcc
    have hid0 : iteratedDerivWithin 0 H (Set.uIcc (p : ℝ) ((p : ℝ) + ε)) (p : ℝ) = H (p : ℝ) := by
      simp [iteratedDerivWithin_zero]
    have hid1 : iteratedDerivWithin 1 H (Set.uIcc (p : ℝ) ((p : ℝ) + ε)) (p : ℝ) =
        deriv H (p : ℝ) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hH_cd.contDiffAt.of_le (by norm_num)) hp_mem,
        iteratedDeriv_one]
    have hid2 : iteratedDerivWithin 2 H (Set.uIcc (p : ℝ) ((p : ℝ) + ε)) (p : ℝ) =
        iteratedDeriv 2 H (p : ℝ) :=
      iteratedDerivWithin_eq_iteratedDeriv hu (hH_cd.contDiffAt.of_le (by norm_num)) hp_mem
    rw [hid0, hid1, hid2, hH_val, hH_d1, hH_d2]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul,
      Nat.factorial_one, pow_one, Nat.factorial_two]
    norm_num; ring
  rw [htw] at hrem
  have hx'_nonneg : 0 ≤ x' := by
    have hx'_u := Set.uIoo_subset_uIcc_self hx'; rw [Set.mem_uIcc] at hx'_u
    have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    rcases hx'_u with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hd3 : |iteratedDeriv 3 H x'| ≤ 8 * π ^ 3 / (q * (q - 1)) + (Real.log q) ^ 3 := by
    have hexp_cd : ContDiffAt ℝ 3 (fun s : ℝ ↦ q ^ (-s)) x' := by
      have h : (fun s : ℝ ↦ q ^ (-s)) = fun s ↦ Real.exp (-Real.log q * s) := by
        ext s; rw [Real.rpow_def_of_pos hq0]; ring_nf
      rw [h]; exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
    change |iteratedDeriv 3 (rawSumReal q - fun s : ℝ ↦ q ^ (-s)) x'| ≤ _
    rw [iteratedDeriv_sub ((contDiff_rawSumReal hq (n := (3 : ℕ))).contDiffAt) hexp_cd,
      iteratedDeriv_rpow_neg q hq0 3 x']
    have hexp_le : |(-Real.log q) ^ 3 * q ^ (-x')| ≤ (Real.log q) ^ 3 := by
      rw [abs_mul, abs_pow, abs_neg, abs_of_pos hlog, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (by simpa using Real.rpow_le_rpow_of_exponent_le hq.le (neg_nonpos.mpr hx'_nonneg))
    exact (abs_sub _ _).trans (add_le_add (abs_iteratedDeriv_three_rawSumReal_le hq x') hexp_le)
  rw [hrem, show (p : ℝ) + ε - (p : ℝ) = ε by ring, abs_div, abs_mul, abs_pow,
    show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  calc |iteratedDeriv 3 H x'| * |ε| ^ 3 / 6
    _ ≤ (8 * π ^ 3 / (q * (q - 1)) + (Real.log q) ^ 3) * |ε| ^ 3 / 6 := by gcongr
    _ = M * |ε| ^ 3 := by dsimp [M]; ring

/-- Asymptotic displacement law (`prop:disp-asymp`):
for fixed $q > 1$, there exist $C > 0$ and $P_0$ such that every prime $p \ge P_0$ admits a
companion zero $x \in (p - 1, p)$ with
$|(p - x) - \frac{\log q}{K(q, p)} q^{-p}| \le C (\frac{\log q}{K(q, p)} q^{-p}) q^{-p}$. -/
theorem exists_companion_zero_asymp {q : ℝ} (hq : 1 < q) :
    ∃ C > 0, ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∃ x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ), primeIndicatorReal q x = 0 ∧
        |((p : ℝ) - x) - (Real.log q / curvatureK q p) * q ^ (-(p : ℝ))| ≤
          C * ((Real.log q / curvatureK q p) * q ^ (-(p : ℝ))) * q ^ (-(p : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hKl_pos : 0 < kLower q := kLower_pos hq
  let M : ℝ := (8 * π ^ 3 / (q * (q - 1)) + (Real.log q) ^ 3) / 6
  have hM_pos : 0 < M := by positivity
  let C₀ : ℝ := 4 * M * Real.log q / (kLower q) ^ 2 + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let T : ℝ := min ((1 / 2) / C₀) ((1 / 3) * (kLower q / Real.log q))
  have hT_pos : 0 < T := lt_min (by positivity) (by positivity)
  obtain ⟨P₁, hP₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop hq).eventually (gt_mem_nhds hT_pos))
  refine ⟨C₀, hC₀_pos, max 5 P₁, fun p hp hp_ge ↦ ?_⟩
  have hp5 : 5 ≤ p := le_trans (le_max_left 5 P₁) hp_ge
  have hpP₁ : P₁ ≤ p := le_trans (le_max_right 5 P₁) hp_ge
  have hqp_lt : q ^ (-(p : ℝ)) < T := hP₁ p hpP₁
  have hδ_le : C₀ * q ^ (-(p : ℝ)) ≤ 1 / 2 :=
    calc C₀ * q ^ (-(p : ℝ)) ≤ C₀ * ((1 / 2) / C₀) :=
          mul_le_mul_of_nonneg_left ((hqp_lt.le).trans (min_le_left _ _)) hC₀_pos.le
      _ = 1 / 2 := mul_div_cancel₀ _ hC₀_pos.ne'
  have hr₀_le : (3 / 2 : ℝ) * ((Real.log q / kLower q) * q ^ (-(p : ℝ))) ≤ 1 / 2 :=
    calc (3 / 2 : ℝ) * ((Real.log q / kLower q) * q ^ (-(p : ℝ)))
      _ ≤ (3 / 2 : ℝ) * ((Real.log q / kLower q) * ((1 / 3) * (kLower q / Real.log q))) := by
            gcongr; exact (hqp_lt.le).trans (min_le_right _ _)
      _ = 1 / 2 := by field_simp [hKl_pos.ne', hlog.ne']
  have hK_bounds := curvatureK_bounds hq hp hp5
  have hb_pos : 0 < curvatureK q p := lt_of_lt_of_le hKl_pos hK_bounds.1
  let a : ℝ := Real.log q * q ^ (-(p : ℝ))
  let b : ℝ := curvatureK q p
  let r₀ : ℝ := a / b
  let δ : ℝ := C₀ * q ^ (-(p : ℝ))
  let ε₀ : ℝ := -r₀
  let ε_neg : ℝ := ε₀ * (1 + δ)
  let ε_pos : ℝ := ε₀ * (1 - δ)
  have hr₀_pos : 0 < r₀ := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_le' : δ ≤ 1 / 2 := hδ_le
  have hε_ord : -1 / 2 ≤ ε_neg ∧ ε_neg < ε_pos ∧ ε_pos < 0 := by
    have hr₀_K : r₀ ≤ (Real.log q / kLower q) * q ^ (-(p : ℝ)) := by
      dsimp [r₀, a, b]
      calc Real.log q * q ^ (-(p : ℝ)) / curvatureK q p
        _ ≤ Real.log q * q ^ (-(p : ℝ)) / kLower q :=
              div_le_div_of_nonneg_left (by positivity) hKl_pos hK_bounds.1
        _ = (Real.log q / kLower q) * q ^ (-(p : ℝ)) := by ring
    refine ⟨?_, ?_, ?_⟩
    · have : -ε_neg ≤ 1 / 2 :=
        calc -ε_neg = (1 + δ) * r₀ := by dsimp [ε_neg, ε₀]; ring
          _ ≤ (3 / 2) * ((Real.log q / kLower q) * q ^ (-(p : ℝ))) :=
                mul_le_mul (by linarith) hr₀_K hr₀_pos.le (by norm_num)
          _ ≤ 1 / 2 := hr₀_le
      linarith
    · change -r₀ * (1 + δ) < -r₀ * (1 - δ)
      nlinarith [mul_pos hr₀_pos hδ_pos]
    · change -r₀ * (1 - δ) < 0
      nlinarith [mul_pos hr₀_pos (by linarith : 0 < 1 - δ)]
  have hC₀_dom : (27 / 8 : ℝ) * M * r₀ < b * δ := by
    have hsq_le : (kLower q) ^ 2 ≤ b ^ 2 := by
      exact pow_le_pow_left₀ hKl_pos.le hK_bounds.1 2
    have h1 : (27 / 8 : ℝ) * M * Real.log q < 4 * M * Real.log q + (kLower q) ^ 2 := by
      have hm1 : 0 < M * Real.log q := mul_pos hM_pos hlog
      have hm2 : 0 < (kLower q) ^ 2 := sq_pos_of_pos hKl_pos
      linarith
    have h2 : (4 * M * Real.log q + (kLower q) ^ 2) / (kLower q) ^ 2 = C₀ := by
      dsimp [C₀]; field_simp [hKl_pos.ne']
    have h3 : (27 / 8 : ℝ) * M * Real.log q / b ^ 2 < C₀ :=
      calc (27 / 8 : ℝ) * M * Real.log q / b ^ 2
        _ ≤ (27 / 8 : ℝ) * M * Real.log q / (kLower q) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hKl_pos) hsq_le
        _ < (4 * M * Real.log q + (kLower q) ^ 2) / (kLower q) ^ 2 :=
              div_lt_div_of_pos_right h1 (sq_pos_of_pos hKl_pos)
        _ = C₀ := h2
    calc (27 / 8 : ℝ) * M * r₀
      _ = b * ((27 / 8 : ℝ) * M * Real.log q / b ^ 2) * q ^ (-(p : ℝ)) := by
            dsimp [r₀, a]; field_simp [hb_pos.ne']
      _ < b * C₀ * q ^ (-(p : ℝ)) := by gcongr
      _ = b * δ := by dsimp [δ]; ring
  have hTaylor := taylor2_sub_rpow_bound hq hp hp5
  have hH_neg_pos : 0 < rawSumReal q ((p : ℝ) + ε_neg) - q ^ (-((p : ℝ) + ε_neg)) := by
    have hT := hTaylor ε_neg hε_ord.1 (hε_ord.2.1.trans hε_ord.2.2)
    have hquad : a * ε_neg + b * ε_neg ^ 2 = b * r₀ ^ 2 * (1 + δ) * δ := by
      have ha_eq : a = b * r₀ := (mul_div_cancel₀ a hb_pos.ne').symm
      dsimp [ε_neg, ε₀]; rw [ha_eq]; ring
    have habs : |ε_neg| = (1 + δ) * r₀ := by
      have hneg_pos : 0 < (1 + δ) * r₀ := by positivity
      change |-r₀ * (1 + δ)| = _
      rw [show -r₀ * (1 + δ) = -((1 + δ) * r₀) by ring, abs_neg, abs_of_pos hneg_pos]
    have hcub : |ε_neg| ^ 3 ≤ (27 / 8 : ℝ) * r₀ ^ 3 := by
      rw [habs]
      calc ((1 + δ) * r₀) ^ 3 ≤ ((3 / 2 : ℝ) * r₀) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) 3
        _ = (27 / 8 : ℝ) * r₀ ^ 3 := by ring
    have hbd1 : M * |ε_neg| ^ 3 < b * r₀ ^ 2 * δ :=
      calc M * |ε_neg| ^ 3 ≤ M * ((27 / 8 : ℝ) * r₀ ^ 3) :=
            mul_le_mul_of_nonneg_left hcub hM_pos.le
        _ = r₀ ^ 2 * ((27 / 8 : ℝ) * M * r₀) := by ring
        _ < r₀ ^ 2 * (b * δ) := mul_lt_mul_of_pos_left hC₀_dom (sq_pos_of_pos hr₀_pos)
        _ = b * r₀ ^ 2 * δ := by ring
    have hbd2 : b * r₀ ^ 2 * δ ≤ b * r₀ ^ 2 * (1 + δ) * δ := by
      have hsq : 0 ≤ b * r₀ ^ 2 * δ ^ 2 := by positivity
      linarith
    have hrem_lt : M * |ε_neg| ^ 3 < b * r₀ ^ 2 * (1 + δ) * δ := hbd1.trans_le hbd2
    change |(rawSumReal q _ - _) - (a * ε_neg + b * ε_neg ^ 2)| ≤ M * |ε_neg| ^ 3 at hT
    linarith [(abs_le.mp hT).1, hquad]
  have hH_pos_neg : rawSumReal q ((p : ℝ) + ε_pos) - q ^ (-((p : ℝ) + ε_pos)) < 0 := by
    have hT := hTaylor ε_pos (hε_ord.1.trans hε_ord.2.1.le) hε_ord.2.2
    have hquad : a * ε_pos + b * ε_pos ^ 2 = -(b * r₀ ^ 2 * (1 - δ) * δ) := by
      have ha_eq : a = b * r₀ := (mul_div_cancel₀ a hb_pos.ne').symm
      dsimp [ε_pos, ε₀]; rw [ha_eq]; ring
    have habs : |ε_pos| = (1 - δ) * r₀ := by
      have hpos1 : 0 < (1 - δ) * r₀ := mul_pos (by linarith) hr₀_pos
      change |-r₀ * (1 - δ)| = _
      rw [show -r₀ * (1 - δ) = -((1 - δ) * r₀) by ring, abs_neg, abs_of_pos hpos1]
    have hcub : |ε_pos| ^ 3 ≤ r₀ ^ 3 := by
      rw [habs]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) hr₀_pos.le)
        (mul_le_of_le_one_left hr₀_pos.le (by linarith)) 3
    have hMr : M * r₀ < (1 / 2 : ℝ) * (b * δ) := by
      have hm_pos : 0 < M * r₀ := mul_pos hM_pos hr₀_pos
      linarith [hC₀_dom]
    have hbd1 : M * |ε_pos| ^ 3 < (1 / 2 : ℝ) * b * r₀ ^ 2 * δ :=
      calc M * |ε_pos| ^ 3 ≤ r₀ ^ 2 * (M * r₀) := by
            calc M * |ε_pos| ^ 3 ≤ M * r₀ ^ 3 := mul_le_mul_of_nonneg_left hcub hM_pos.le
              _ = r₀ ^ 2 * (M * r₀) := by ring
        _ < r₀ ^ 2 * ((1 / 2 : ℝ) * (b * δ)) := mul_lt_mul_of_pos_left hMr (sq_pos_of_pos hr₀_pos)
        _ = (1 / 2 : ℝ) * b * r₀ ^ 2 * δ := by ring
    have hbd2 : (1 / 2 : ℝ) * b * r₀ ^ 2 * δ ≤ b * r₀ ^ 2 * (1 - δ) * δ := by
      have hpos : 0 ≤ b * r₀ ^ 2 * δ * (1 / 2 - δ) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hrem_lt : M * |ε_pos| ^ 3 < b * r₀ ^ 2 * (1 - δ) * δ := hbd1.trans_le hbd2
    change |(rawSumReal q _ - _) - (a * ε_pos + b * ε_pos ^ 2)| ≤ M * |ε_pos| ^ 3 at hT
    linarith [(abs_le.mp hT).2, hquad]
  have hH_cont : ContinuousOn (fun x ↦ rawSumReal q x - q ^ (-x))
      (Set.Icc ((p : ℝ) + ε_neg) ((p : ℝ) + ε_pos)) := by
    have hexp : Continuous (fun t : ℝ ↦ q ^ (-t)) := by
      have h : (fun t : ℝ ↦ q ^ (-t)) = fun t ↦ Real.exp (-Real.log q * t) := by
        ext t; rw [Real.rpow_def_of_pos hq0]; ring_nf
      rw [h]; exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact ((continuous_rawSumReal hq).sub hexp).continuousOn
  obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Icc' (by linarith [hε_ord.2.1]) hH_cont
    ⟨hH_pos_neg.le, hH_neg_pos.le⟩
  refine ⟨x, ⟨by linarith [hx_mem.1, hε_ord.1], by linarith [hx_mem.2, hε_ord.2.2]⟩, ?_, ?_⟩
  · dsimp only at hx0; rw [primeIndicatorReal_def, hx0, mul_zero]
  · rw [abs_le]
    have hpx_lo : r₀ * (1 - δ) ≤ (p : ℝ) - x := by
      dsimp [ε_pos, ε₀] at hx_mem; linarith [hx_mem.2]
    have hpx_hi : (p : ℝ) - x ≤ r₀ * (1 + δ) := by
      dsimp [ε_neg, ε₀] at hx_mem; linarith [hx_mem.1]
    have hr₀_eq : r₀ = (Real.log q / curvatureK q p) * q ^ (-(p : ℝ)) := by
      dsimp [r₀, a, b]; ring
    have hmul : r₀ * δ = C₀ * r₀ * q ^ (-(p : ℝ)) := by dsimp [δ]; ring
    rw [← hr₀_eq]
    constructor <;> linarith [hpx_lo, hpx_hi, hmul]

/-- Uniform exponential fall-off (`cor:disp-bounds`):
for fixed $q > 1$, there exist $0 < c_1 \le c_2$ such that every odd prime $p \ge 5$ admits a
companion zero $x \in (p - 1, p)$ with
$\frac{\log q}{c_2} q^{-p} \le p - x \le \frac{\log q}{c_1} q^{-p}$. -/
theorem exists_companion_zero_bounds {q : ℝ} (hq : 1 < q) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ p : ℕ, p.Prime → 5 ≤ p →
      ∃ x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ), primeIndicatorReal q x = 0 ∧
        (Real.log q / c₂) * q ^ (-(p : ℝ)) ≤ (p : ℝ) - x ∧
        (p : ℝ) - x ≤ (Real.log q / c₁) * q ^ (-(p : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  obtain ⟨C, hC, P₀, hP₀⟩ := exists_companion_zero_asymp hq
  obtain ⟨P₁, hP₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop hq).eventually (gt_mem_nhds (by positivity : 0 < 1 / (2 * C))))
  let P : ℕ := max 5 (max P₀ P₁)
  let S : Finset ℕ := (Finset.range P).filter (fun p ↦ p.Prime ∧ 5 ≤ p)
  have hex_fin : ∀ p : ℕ, p ∈ S →
      ∃ x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ), primeIndicatorReal q x = 0 := fun p hp ↦ by
    simp only [S, Finset.mem_filter] at hp; exact exists_left_companion_zero hq hp.2.1 hp.2.2
  choose xFin hxFin_mem hxFin_zero using fun p (hp : p ∈ S) ↦ hex_fin p hp
  let kFin : ℕ → ℝ := fun p ↦
    if hp : p ∈ S then Real.log q * q ^ (-(p : ℝ)) / ((p : ℝ) - (xFin p hp)) else 1
  have hkFin_pos : ∀ p ∈ S, 0 < kFin p := fun p hp ↦ by
    dsimp [kFin]; rw [dite_eq_left hp]
    have hpx : 0 < (p : ℝ) - xFin p hp := sub_pos.mpr (hxFin_mem p hp).2
    positivity
  let c₁_asymp : ℝ := (2 / 3) * kLower q
  let c₂_asymp : ℝ := 2 * kUpper q
  have hc₁_asymp_pos : 0 < c₁_asymp := mul_pos (by norm_num) (kLower_pos hq)
  have hc₂_asymp_pos : 0 < c₂_asymp :=
    mul_pos two_pos (lt_of_lt_of_le (kLower_pos hq) (kLower_le_kUpper hq))
  have hc_asymp_le : c₁_asymp ≤ c₂_asymp := by
    have := kLower_le_kUpper hq; dsimp [c₁_asymp, c₂_asymp]; linarith [kLower_pos hq]
  let invSum : ℝ := (∑ p ∈ S, (kFin p)⁻¹) + 1
  have hinvSum_pos : 0 < invSum := by
    have hs : 0 ≤ ∑ p ∈ S, (kFin p)⁻¹ :=
      Finset.sum_nonneg fun p hp ↦ (inv_pos.mpr (hkFin_pos p hp)).le
    dsimp [invSum]; linarith
  let c₁ : ℝ := min c₁_asymp invSum⁻¹
  let c₂ : ℝ := max c₂_asymp (∑ p ∈ S, kFin p)
  have hc₁_pos : 0 < c₁ := lt_min hc₁_asymp_pos (inv_pos.mpr hinvSum_pos)
  have hc₁_le_c₂ : c₁ ≤ c₂ := (min_le_left _ _).trans (hc_asymp_le.trans (le_max_left _ _))
  refine ⟨c₁, c₂, hc₁_pos, hc₁_le_c₂, fun p hp hp5 ↦ ?_⟩
  by_cases hp_lt : p < P
  · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp, hp5⟩
    have hk_pos : 0 < kFin p := hkFin_pos p hpS
    have hc₁_le_k : c₁ ≤ kFin p := by
      have hle_inv : (kFin p)⁻¹ < invSum := by
        have hsingle : (kFin p)⁻¹ ≤ ∑ r ∈ S, (kFin r)⁻¹ :=
          Finset.single_le_sum (fun r hr ↦ (inv_pos.mpr (hkFin_pos r hr)).le) hpS
        dsimp [invSum]; linarith
      exact (min_le_right _ _).trans ((inv_lt_inv₀ hinvSum_pos (inv_pos.mpr hk_pos)).mpr hle_inv
        |>.le.trans_eq (inv_inv _))
    have hk_le_c₂ : kFin p ≤ c₂ :=
      (Finset.single_le_sum (fun r hr ↦ (hkFin_pos r hr).le) hpS).trans (le_max_right _ _)
    have hpx_eq : (p : ℝ) - xFin p hpS = (Real.log q / kFin p) * q ^ (-(p : ℝ)) := by
      have hpx_pos : (p : ℝ) - xFin p hpS ≠ 0 := (sub_pos.mpr (hxFin_mem p hpS).2).ne'
      dsimp [kFin]; rw [dite_eq_left hpS]
      field_simp [hpx_pos, hlog.ne', (Real.rpow_pos_of_pos hq0 _).ne']
    refine ⟨xFin p hpS, hxFin_mem p hpS, hxFin_zero p hpS, ?_, ?_⟩
    · rw [hpx_eq]; gcongr
    · rw [hpx_eq]; gcongr
  · have hpP : P ≤ p := not_lt.mp hp_lt
    have hpP₀ : P₀ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpP
    have hpP₁ : P₁ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpP
    obtain ⟨x, hx_mem, hx_zero, hx_est⟩ := hP₀ p hp hpP₀
    have hCqp : C * q ^ (-(p : ℝ)) ≤ 1 / 2 :=
      calc C * q ^ (-(p : ℝ)) ≤ C * (1 / (2 * C)) :=
            mul_le_mul_of_nonneg_left (hP₁ p hpP₁).le hC.le
        _ = 1 / 2 := by field_simp [hC.ne']
    have hK_bd := curvatureK_bounds hq hp hp5
    have hK_pos : 0 < curvatureK q p := lt_of_lt_of_le (kLower_pos hq) hK_bd.1
    let r₀ : ℝ := (Real.log q / curvatureK q p) * q ^ (-(p : ℝ))
    have hr₀_pos : 0 < r₀ := by positivity
    have hx_abs : |(p : ℝ) - x - r₀| ≤ (1 / 2) * r₀ := by
      refine hx_est.trans ?_
      calc C * r₀ * q ^ (-(p : ℝ)) = (C * q ^ (-(p : ℝ))) * r₀ := by ring
        _ ≤ (1 / 2) * r₀ := mul_le_mul_of_nonneg_right hCqp hr₀_pos.le
    have hx_lo : (1 / 2) * r₀ ≤ (p : ℝ) - x := by linarith [(abs_le.mp hx_abs).1]
    have hx_hi : (p : ℝ) - x ≤ (3 / 2) * r₀ := by linarith [(abs_le.mp hx_abs).2]
    refine ⟨x, hx_mem, hx_zero, ?_, ?_⟩
    · calc (Real.log q / c₂) * q ^ (-(p : ℝ))
        _ ≤ (Real.log q / c₂_asymp) * q ^ (-(p : ℝ)) := by gcongr; exact le_max_left _ _
        _ ≤ (1 / 2) * r₀ := by
              dsimp [c₂_asymp, r₀]
              have hdiv : 1 / (2 * kUpper q) ≤ (1 / 2) / curvatureK q p := by
                rw [div_le_div_iff₀ (by positivity) hK_pos]; nlinarith [hK_bd.2]
              calc (Real.log q / (2 * kUpper q)) * q ^ (-(p : ℝ))
                _ = (Real.log q * q ^ (-(p : ℝ))) * (1 / (2 * kUpper q)) := by ring
                _ ≤ (Real.log q * q ^ (-(p : ℝ))) * ((1 / 2) / curvatureK q p) :=
                      mul_le_mul_of_nonneg_left hdiv (by positivity)
                _ = (1 / 2) * ((Real.log q / curvatureK q p) * q ^ (-(p : ℝ))) := by ring
        _ ≤ (p : ℝ) - x := hx_lo
    · calc (p : ℝ) - x ≤ (3 / 2) * r₀ := hx_hi
        _ ≤ (Real.log q / c₁_asymp) * q ^ (-(p : ℝ)) := by
              dsimp [c₁_asymp, r₀]
              have hdiv : (3 / 2 : ℝ) / curvatureK q p ≤ 1 / ((2 / 3) * kLower q) := by
                rw [div_le_div_iff₀ hK_pos (by positivity)]; nlinarith [hK_bd.1]
              calc (3 / 2 : ℝ) * ((Real.log q / curvatureK q p) * q ^ (-(p : ℝ)))
                _ = (Real.log q * q ^ (-(p : ℝ))) * ((3 / 2 : ℝ) / curvatureK q p) := by ring
                _ ≤ (Real.log q * q ^ (-(p : ℝ))) * (1 / ((2 / 3) * kLower q)) :=
                      mul_le_mul_of_nonneg_left hdiv (by positivity)
                _ = (Real.log q / ((2 / 3) * kLower q)) * q ^ (-(p : ℝ)) := by ring
        _ ≤ (Real.log q / c₁) * q ^ (-(p : ℝ)) := by gcongr; exact min_le_left _ _

/-! ### Uniqueness in $(p - 1, p)$ (`conj:uniqueness-companion`, `thm:uniq-companion-F`) -/

/-- Local conjecture statement (`conj:uniqueness-companion`): for real $q > 1$, every odd
prime $p \ge 5$ has a unique zero of $\mathfrak{F}(\cdot, q)$ in $(p - 1, p)$. -/
@[expose] def UniquenessCompanionConjecture (q : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃! x : ℝ, x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ) ∧ primeIndicatorReal q x = 0

/-- Definitional unfolding of `UniquenessCompanionConjecture`. -/
theorem UniquenessCompanionConjecture_def (q : ℝ) :
    UniquenessCompanionConjecture q =
      (∀ p : ℕ, p.Prime → 5 ≤ p →
        ∃! x : ℝ, x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ) ∧ primeIndicatorReal q x = 0) := rfl

/-- Conditional uniqueness of the companion zero in $(p - 1, p)$ (`thm:uniq-companion-F`):
under `(L0)`, `(M0)`, and `(C0)`, $\mathfrak{F}(\cdot, q)$ has a unique zero in $(p - 1, p)$. -/
theorem unique_left_companion_zero_of_conditions {q : ℝ} (hq : 1 < q) {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) {α : ℝ} (hα : α ∈ Set.Ioo 0 (1 / 2))
    (hL0 : q ^ (-2 : ℝ) ≤ Real.cos (π * α / 2) ^ 2)
    (hM0 : q ^ (-4 - α) ≤ Real.sin (π * α) ^ 2 * fejerMass q)
    (hC0 : α ≤ curvatureK q p / (T3 q p α + (Real.log q) ^ 3 * q ^ (-(p : ℝ)))) :
    ∃! x : ℝ, x ∈ Set.Ioo ((p : ℝ) - 1) (p : ℝ) ∧ primeIndicatorReal q x = 0 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hα_Ioc : α ∈ Set.Ioc 0 (1 / 2) := ⟨hα.1, hα.2.le⟩
  have hpos_left_mid : ∀ x ∈ Set.Ioo ((p : ℝ) - 1) ((p : ℝ) - α),
      0 < primeIndicatorReal q x := by
    intro x hx; rw [primeIndicatorReal_def]; refine mul_pos (mul_pos hq1 hq0) (sub_pos.mpr ?_)
    by_cases hxL : x ≤ (p : ℝ) - 1 + α
    · have hS := rawSumReal_ge_of_mem_leftWindow hq hp_odd hα_Ioc ⟨hx.1, hxL⟩
      have h4_lt : (4 : ℝ) < x := by
        have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        linarith [hx.1]
      have hexp_lt : q ^ (-x) < q ^ (-4 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
      have hq4_eq : q ^ (-4 : ℝ) = q ^ (-2 : ℝ) * q ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hq0]; norm_num
      calc q ^ (-x) < q ^ (-4 : ℝ) := hexp_lt
        _ = q ^ (-2 : ℝ) * q ^ (-2 : ℝ) := hq4_eq
        _ ≤ q ^ (-2 : ℝ) * Real.cos (π * α / 2) ^ 2 :=
              mul_le_mul_of_nonneg_left hL0 (by positivity)
        _ ≤ rawSumReal q x := hS
    · have hxM : x ∈ middleWindow p α := ⟨le_of_not_ge hxL, hx.2.le⟩
      have hS := rawSumReal_gt_of_mem_middleWindow hq p hα_Ioc hxM
      have hexp_le : q ^ (-x) ≤ q ^ (-4 - α) := by
        have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith [hxM.1])
      exact (hexp_le.trans hM0).trans_lt hS
  have hderiv2_pos : ∀ x ∈ Set.Ioo ((p : ℝ) - α) (p : ℝ),
      0 < iteratedDeriv 2 (primeIndicatorReal q) x := by
    intro x hx; rw [iteratedDeriv_primeIndicatorReal_eq hq 2 x]
    have hsq : (-Real.log q) ^ 2 = (Real.log q) ^ 2 := by ring
    rw [hsq]; refine mul_pos (mul_pos hq1 hq0) ?_
    have hK_eq : iteratedDeriv 2 (rawSumReal q) (p : ℝ) - (Real.log q) ^ 2 * q ^ (-(p : ℝ)) =
        2 * curvatureK q p := by
      have hid := iteratedDeriv_two_primeIndicatorReal_eq_curvatureK hq p
      rw [iteratedDeriv_primeIndicatorReal_eq hq 2 (p : ℝ), hsq] at hid
      exact mul_left_cancel₀ (mul_ne_zero hq1.ne' hq0.ne') (by linarith [hid])
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (iteratedDeriv 2 (rawSumReal q)) hx.2
      ((contDiff_rawSumReal hq (n := (3 : ℕ))).continuous_iteratedDeriv 2 (by decide)).continuousOn
      ((contDiff_rawSumReal hq (n := (3 : ℕ))).differentiable_iteratedDeriv 2
        (by decide)).differentiableOn
    have hξ_Icc : ξ ∈ Set.Icc ((p : ℝ) - α) ((p : ℝ) + α) :=
      ⟨by linarith [hx.1, hξ_mem.1], by linarith [hξ_mem.2, hα.1]⟩
    have hpx_pos : 0 < (p : ℝ) - x := sub_pos.mpr hx.2
    have hdiff_S2 : |iteratedDeriv 2 (rawSumReal q) (p : ℝ) -
        iteratedDeriv 2 (rawSumReal q) x| ≤ T3 q p α * α := by
      have hmul : iteratedDeriv 2 (rawSumReal q) (p : ℝ) - iteratedDeriv 2 (rawSumReal q) x =
          iteratedDeriv 3 (rawSumReal q) ξ * ((p : ℝ) - x) := by
        rw [iteratedDeriv_succ (n := 2), hξ_eq, div_mul_cancel₀ _ hpx_pos.ne']
      rw [hmul, abs_mul, abs_of_pos hpx_pos]
      exact mul_le_mul (abs_iteratedDeriv_three_rawSumReal_le_T3 hq p hξ_Icc)
        (by linarith [hx.1]) hpx_pos.le (T3_nonneg hq p hα.1.le)
    have hden_pos : 0 < T3 q p α + (Real.log q) ^ 3 * q ^ (-(p : ℝ)) := by
      have := T3_nonneg hq p hα.1.le; positivity
    have hT3_lt_K : T3 q p α * α < curvatureK q p := by
      have hC0' := (le_div_iff₀ hden_pos).mp hC0
      have hpos_extra : 0 < (Real.log q) ^ 3 * q ^ (-(p : ℝ)) * α := by
        have := hα.1; positivity
      linarith
    have hexp_lt_K : (Real.log q) ^ 2 * (q ^ (-x) - q ^ (-(p : ℝ))) < curvatureK q p := by
      have hqx_lt : q ^ (-x) < q ^ (-(p : ℝ) + α) :=
        Real.rpow_lt_rpow_of_exponent_lt hq (by linarith [hx.1])
      rw [Real.rpow_add hq0] at hqx_lt
      calc (Real.log q) ^ 2 * (q ^ (-x) - q ^ (-(p : ℝ)))
        _ < (Real.log q) ^ 2 * (q ^ (-(p : ℝ)) * (q ^ α - 1)) :=
              mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hlog)
        _ = (Real.log q) ^ 2 * q ^ (-(p : ℝ)) * (q ^ α - 1) := by ring
        _ < kLower q := sq_log_mul_rpow_neg_mul_sub_one_lt_kLower hq hp5 hα
        _ ≤ curvatureK q p := (curvatureK_bounds hq hp hp5).1
    linarith [(abs_le.mp hdiff_S2).2, hK_eq]
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := exists_left_companion_zero hq hp hp5
  refine ⟨x₀, ⟨hx₀_mem, hx₀_zero⟩, fun y ⟨hy_mem, hy_zero⟩ ↦ ?_⟩
  by_contra hne
  have hx₀_ge : (p : ℝ) - α ≤ x₀ := by
    by_contra hlt; exact (hpos_left_mid x₀ ⟨hx₀_mem.1, not_le.mp hlt⟩).ne' hx₀_zero
  have hy_ge : (p : ℝ) - α ≤ y := by
    by_contra hlt; exact (hpos_left_mid y ⟨hy_mem.1, not_le.mp hlt⟩).ne' hy_zero
  suffices hmono : ∀ a b : ℝ, (p : ℝ) - α ≤ a → a < b → b < (p : ℝ) →
      primeIndicatorReal q a = 0 → primeIndicatorReal q b = 0 → False by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono y x₀ hy_ge hlt hx₀_mem.2 hy_zero hx₀_zero
    · exact hmono x₀ y hx₀_ge hgt hy_mem.2 hx₀_zero hy_zero
  intro a b ha hab hbp ha0 hb0
  have hcont : Continuous (primeIndicatorReal q) := continuous_primeIndicatorReal hq
  obtain ⟨c₁, hc₁_mem, hc₁⟩ := exists_deriv_eq_zero hab hcont.continuousOn (ha0.trans hb0.symm)
  obtain ⟨c₂, hc₂_mem, hc₂⟩ := exists_deriv_eq_zero hbp hcont.continuousOn
    (hb0.trans (primeIndicatorReal_eq_zero_of_prime hq hp).symm)
  have hcont_d : Continuous (deriv (primeIndicatorReal q)) := by
    rw [← iteratedDeriv_one]
    exact (contDiff_primeIndicatorReal hq (n := (2 : ℕ))).continuous_iteratedDeriv 1 (by decide)
  obtain ⟨c₃, hc₃_mem, hc₃⟩ :=
    exists_deriv_eq_zero (hc₁_mem.2.trans hc₂_mem.1) hcont_d.continuousOn (hc₁.trans hc₂.symm)
  have hc₃_Ioo : c₃ ∈ Set.Ioo ((p : ℝ) - α) (p : ℝ) :=
    ⟨by linarith [ha, hc₁_mem.1, hc₃_mem.1], by linarith [hc₃_mem.2, hc₂_mem.2]⟩
  have hpos3 := hderiv2_pos c₃ hc₃_Ioo
  rw [iteratedDeriv_succ', iteratedDeriv_one] at hpos3
  linarith

/-- Explicit joint non-vacuity witness for `thm:uniq-companion-F` at
$q = 100$, $p = 5$, $\alpha = 1/100$. -/
theorem uniqCompanionConditions_witness :
    (100 : ℝ) ^ (-2 : ℝ) ≤ Real.cos (π * (1 / 100) / 2) ^ 2 ∧
      (100 : ℝ) ^ (-4 - (1 / 100 : ℝ)) ≤
        Real.sin (π * (1 / 100)) ^ 2 * fejerMass 100 ∧
      (1 / 100 : ℝ) ≤
        curvatureK 100 5 /
          (T3 100 5 (1 / 100) + (Real.log 100) ^ 3 * (100 : ℝ) ^ (-(5 : ℝ))) := by
  have hq : (1 : ℝ) < 100 := by norm_num
  have hp : Nat.Prime 5 := by decide
  have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
  have hlog_lt : Real.log 100 < 7 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hpow : (100 : ℝ) < Real.exp 7 :=
      calc (100 : ℝ) < 2 ^ 7 := by norm_num
        _ < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ h2e (by norm_num) (by decide)
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hpow
  have hlog_pos : 0 < Real.log 100 := Real.log_pos hq
  refine ⟨?_, ?_, ?_⟩
  · have hcos : (0.999 : ℝ) ≤ Real.cos (π * (1 / 100) / 2) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := π * (1 / 100) / 2); nlinarith
    have hsq := pow_le_pow_left₀ (by norm_num) hcos 2
    have h100 : (100 : ℝ) ^ (-2 : ℝ) = 1 / 10000 := by norm_num
    linarith
  · have hsin : (1 / 50 : ℝ) ≤ Real.sin (π * (1 / 100)) := by
      have hm := Real.mul_le_sin (x := π * (1 / 100)) (by positivity) (by nlinarith [Real.pi_pos])
      have hmul : 2 / π * (π * (1 / 100)) = 1 / 50 := by field_simp [Real.pi_ne_zero]; norm_num
      linarith
    have hsin_sq : (1 / 2500 : ℝ) ≤ Real.sin (π * (1 / 100)) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hsin 2; linarith
    have hmass : (1 / 40000 : ℝ) ≤ fejerMass 100 := by
      have hm := rpow_neg_two_div_four_le_fejerMass hq
      have h100 : (100 : ℝ) ^ (-2 : ℝ) / 4 = 1 / 40000 := by norm_num
      linarith
    have hpow : (100 : ℝ) ^ (-4 - (1 / 100 : ℝ)) ≤ 1 / 100000000 :=
      (Real.rpow_le_rpow_of_exponent_le (x := (100 : ℝ)) (y := -4 - (1 / 100 : ℝ))
        (z := (-4 : ℝ)) (by norm_num) (by norm_num)).trans_eq (by norm_num)
    calc (100 : ℝ) ^ (-4 - (1 / 100 : ℝ)) ≤ 1 / 100000000 := hpow
      _ = (1 / 2500) * (1 / 40000) := by norm_num
      _ ≤ Real.sin (π * (1 / 100)) ^ 2 * fejerMass 100 := by gcongr
  · have hK_lb : (2.46e-4 : ℝ) ≤ curvatureK 100 5 := by
      have hKl := (curvatureK_bounds hq hp (le_refl 5)).1
      rw [kLower_def] at hKl
      have hpi2 : (9.8596 : ℝ) ≤ π ^ 2 := by nlinarith
      have hpi2_hi : π ^ 2 ≤ (9.9225 : ℝ) := by nlinarith
      have hlog2 : (Real.log 100) ^ 2 ≤ 49 := by nlinarith
      have hpow2 : (100 : ℝ) ^ (-2 : ℝ) = 1e-4 := by norm_num
      have hpow3 : (100 : ℝ) ^ (-3 : ℝ) = 1e-6 := by norm_num
      have hpow4 : (100 : ℝ) ^ (-4 : ℝ) = 1e-8 := by norm_num
      have hpow5 : (100 : ℝ) ^ (-5 : ℝ) = 1e-10 := by norm_num
      rw [hpow2, hpow3, hpow4, hpow5] at hKl; nlinarith
    have hT3_ub : T3 100 5 (1 / 100) ≤ (0.015 : ℝ) := by
      have ht := T3_le_tight hq hp (le_refl 5) (α := 1 / 100) (by norm_num)
      dsimp only at ht
      have hB_pos : 0 < (2 - π * (1 / 100))⁻¹ := inv_pos.mpr (by linarith)
      have hB_le : (2 - π * (1 / 100))⁻¹ ≤ (0.5081 : ℝ) :=
        (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
      have hpi3 : π ^ 3 ≤ (31.26 : ℝ) := by
        have := pow_lt_pow_left₀ hpi_hi (by positivity) (by decide : 3 ≠ 0); linarith
      have hpoly_le : 4 * (2 - π * (1 / 100))⁻¹ ^ 2 + 12 * (2 - π * (1 / 100))⁻¹ ^ 3 +
          18 * (2 - π * (1 / 100))⁻¹ ^ 4 + 24 * (2 - π * (1 / 100))⁻¹ ^ 5 ≤ 4.62 := by
        have h2 := pow_le_pow_left₀ hB_pos.le hB_le 2
        have h3 := pow_le_pow_left₀ hB_pos.le hB_le 3
        have h4 := pow_le_pow_left₀ hB_pos.le hB_le 4
        have h5 := pow_le_pow_left₀ hB_pos.le hB_le 5
        linarith
      have hloc_le : localThirdDerivSup 5 (1 / 100) ≤ 8 * 31.26 :=
        (localThirdDerivSup_le 5 (1 / 100)).trans (by linarith)
      have h100_5 : (100 : ℝ) ^ (-5 : ℝ) = 1e-10 := by norm_num
      have hfrac : π ^ 3 / (100 * (100 - 1)) *
          (4 * (2 - π * (1 / 100))⁻¹ ^ 2 + 12 * (2 - π * (1 / 100))⁻¹ ^ 3 +
            18 * (2 - π * (1 / 100))⁻¹ ^ 4 + 24 * (2 - π * (1 / 100))⁻¹ ^ 5) ≤
          (31.26 / 9900) * 4.62 := by
        have h0 : 0 ≤ π ^ 3 / (100 * (100 - 1)) := by positivity
        have h1 : π ^ 3 / (100 * (100 - 1)) ≤ 31.26 / 9900 := by linarith
        nlinarith [show 0 ≤ 4 * (2 - π * (1 / 100))⁻¹ ^ 2 + 12 * (2 - π * (1 / 100))⁻¹ ^ 3 +
            18 * (2 - π * (1 / 100))⁻¹ ^ 4 + 24 * (2 - π * (1 / 100))⁻¹ ^ 5 by positivity]
      rw [h100_5] at ht; linarith
    have hlog3 : (Real.log 100) ^ 3 * (100 : ℝ) ^ (-(5 : ℝ)) ≤ 343e-10 := by
      have h3 : (Real.log 100) ^ 3 ≤ 7 ^ 3 := pow_le_pow_left₀ hlog_pos.le hlog_lt.le 3
      have h5 : (100 : ℝ) ^ (-(5 : ℝ)) = 1e-10 := by norm_num
      rw [h5]; nlinarith
    have hden_pos : 0 < T3 100 5 (1 / 100) + (Real.log 100) ^ 3 * (100 : ℝ) ^ (-(5 : ℝ)) := by
      have := T3_nonneg hq 5 (by norm_num : (0 : ℝ) ≤ 1 / 100); positivity
    rw [le_div_iff₀ hden_pos]; linarith

/-- Uniqueness of the companion zero in $(4, 5)$ at $q = 100$, instantiated from
`unique_left_companion_zero_of_conditions` and `uniqCompanionConditions_witness`. -/
theorem unique_left_companion_zero_100_5 :
    ∃! x : ℝ, x ∈ Set.Ioo ((5 : ℝ) - 1) (5 : ℝ) ∧ primeIndicatorReal 100 x = 0 := by
  obtain ⟨hL0, hM0, hC0⟩ := uniqCompanionConditions_witness
  exact unique_left_companion_zero_of_conditions (by norm_num) (by decide) (le_refl 5)
    (by norm_num : (1 / 100 : ℝ) ∈ Set.Ioo 0 (1 / 2)) hL0 hM0 hC0

/-! ### Newton Refinement (`rem:newton`) -/

/-- Truncated curvature $K_M(q, p) = \frac{1}{2}\big(\sum_{2 \le i \le M} q^{-i}\phi_i''(p) -
(\log q)^2 q^{-p}\big)$. -/
@[expose] noncomputable def curvatureTrunc (q : ℝ) (p M : ℕ) : ℝ :=
  (1 / 2) * ((∑ i ∈ Finset.Icc 2 M,
    q ^ (-(i : ℝ)) * iteratedDeriv 2 (fun x ↦ phiReal x i) (p : ℝ)) -
    q ^ (-(p : ℝ)) * (Real.log q) ^ 2)

/-- Definitional unfolding of `curvatureTrunc`. -/
theorem curvatureTrunc_def (q : ℝ) (p M : ℕ) :
    curvatureTrunc q p M = (1 / 2) * ((∑ i ∈ Finset.Icc 2 M,
      q ^ (-(i : ℝ)) * iteratedDeriv 2 (fun x ↦ phiReal x i) (p : ℝ)) -
      q ^ (-(p : ℝ)) * (Real.log q) ^ 2) := rfl

/-- Initial Newton displacement $\Delta_p^{(0)}(q) = \frac{\log q}{K_M(q, p)} q^{-p}$. -/
@[expose] noncomputable def dispZero (q : ℝ) (p M : ℕ) : ℝ :=
  (Real.log q / curvatureTrunc q p M) * q ^ (-(p : ℝ))

/-- Definitional unfolding of `dispZero`. -/
theorem dispZero_def (q : ℝ) (p M : ℕ) :
    dispZero q p M = (Real.log q / curvatureTrunc q p M) * q ^ (-(p : ℝ)) := rfl

/-- One Newton step $x \mapsto x - \mathfrak{F}(x, q) / \mathfrak{F}'(x, q)$ (`rem:newton`). -/
@[expose] noncomputable def newtonStep (q x : ℝ) : ℝ :=
  x - primeIndicatorReal q x / deriv (primeIndicatorReal q) x

/-- Definitional unfolding of `newtonStep`. -/
theorem newtonStep_def (q x : ℝ) :
    newtonStep q x = x - primeIndicatorReal q x / deriv (primeIndicatorReal q) x := rfl

/-- Any zero of $\mathfrak{F}(\cdot, q)$ is a fixed point of `newtonStep q`. -/
theorem newtonStep_eq_self_of_eq_zero {q x : ℝ} (hx : primeIndicatorReal q x = 0) :
    newtonStep q x = x := by
  simp [newtonStep_def, hx]

/-- Relation between `dispZero` and `curvatureTrunc`:
$\Delta_p^{(0)}(q) \cdot K_M(q, p) = (\log q)\, q^{-p}$ whenever $K_M(q, p) \ne 0$. -/
theorem dispZero_mul_curvatureTrunc {q : ℝ} (p M : ℕ) (hK : curvatureTrunc q p M ≠ 0) :
    dispZero q p M * curvatureTrunc q p M = Real.log q * q ^ (-(p : ℝ)) := by
  rw [dispZero_def]; field_simp [hK]

/-- Uniform lower bound $C'_{\sin}(q) \le K_M(q, p)$ for $q > 1$, odd prime $p \ge 5$, and
$M \ge 4$. -/
theorem kLower_le_curvatureTrunc {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {M : ℕ} (hM : 4 ≤ M) :
    kLower q ≤ curvatureTrunc q p M := by
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨h2v, h3v, h4v⟩ := iteratedDeriv_two_phiReal_two_three_four hp hp5
  have hnot_dvd_ne : ∀ i : ℕ, 2 ≤ i → i ≠ p → ¬ ((i : ℤ) ∣ (p : ℤ)) := fun i hi hne h ↦ by
    rcases hp.eq_one_or_self_of_dvd i (Int.ofNat_dvd.mp h) with h1 | hp_eq <;> omega
  let f : ℕ → ℝ := fun i ↦ q ^ (-(i : ℝ)) * iteratedDeriv 2 (fun x ↦ phiReal x i) (p : ℝ)
  have hf2 : f 2 = (π ^ 2 / 2) * q ^ (-2 : ℝ) := by dsimp [f]; rw [h2v]; norm_num; ring
  have hf3 : f 3 = (8 * π ^ 2 / 27) * q ^ (-3 : ℝ) := by dsimp [f]; rw [h3v]; norm_num; ring
  have hf4 : f 4 = (π ^ 2 / 4) * q ^ (-4 : ℝ) := by dsimp [f]; rw [h4v]; norm_num; ring
  have hsplit : ∑ i ∈ Finset.Icc 2 M, f i = (f 2 + f 3 + f 4) + ∑ i ∈ Finset.Icc 5 M, f i := by
    have h4 : Finset.Icc 2 M = insert 2 (insert 3 (insert 4 (Finset.Icc 5 M))) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h4, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]; ring
  have htail : -(2 * π ^ 2 / 3) * q ^ (-(p : ℝ)) ≤ ∑ i ∈ Finset.Icc 5 M, f i := by
    let g : ℕ → ℝ := fun i ↦ if i = p then -(2 * π ^ 2 / 3) * q ^ (-(p : ℝ)) else 0
    have hsum_g : -(2 * π ^ 2 / 3) * q ^ (-(p : ℝ)) ≤ ∑ i ∈ Finset.Icc 5 M, g i := by
      by_cases hpM : p ∈ Finset.Icc 5 M
      · rw [Finset.sum_eq_single p (fun i _ hne ↦ by dsimp [g]; rw [ite_eq_right hne])
          (fun h ↦ absurd hpM h)]
        dsimp [g]; rw [ite_eq_left rfl]
      · rw [Finset.sum_eq_zero (fun i hi ↦ by
          dsimp [g]; exact ite_eq_right_iff.mpr (fun (h : i = p) ↦ absurd (h ▸ hi) hpM))]
        have : 0 ≤ (2 * π ^ 2 / 3) * q ^ (-(p : ℝ)) := by positivity
        linarith
    refine hsum_g.trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [Finset.mem_Icc] at hi; dsimp [g, f]
    split_ifs with h
    · rw [h, mul_comm (-(2 * π ^ 2 / 3))]
      exact mul_le_mul_of_nonneg_left
        (iteratedDeriv_two_phiReal_neg_of_dvd (by omega : 2 ≤ p) (dvd_refl (p : ℤ))).1
        (Real.rpow_nonneg hq0 _)
    · exact mul_nonneg (by positivity)
        (iteratedDeriv_two_phiReal_pos_of_not_dvd (by omega : 1 ≤ i)
          (hnot_dvd_ne i (by omega) h)).le
  rw [kLower_def, curvatureTrunc_def]
  change _ ≤ (1 / 2) * ((∑ i ∈ Finset.Icc 2 M, f i) - q ^ (-(p : ℝ)) * (Real.log q) ^ 2)
  rw [hsplit, hf2, hf3, hf4]; linarith [neg_rpow_five_rem_le hq hp5]

/-- Strict positivity $0 < K_M(q, p)$ for $q > 1$, odd prime $p \ge 5$, and $M \ge 4$. -/
theorem curvatureTrunc_pos {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {M : ℕ} (hM : 4 ≤ M) :
    0 < curvatureTrunc q p M :=
  lt_of_lt_of_le (kLower_pos hq) (kLower_le_curvatureTrunc hq hp hp5 hM)

/-- Strict positivity $0 < \Delta_p^{(0)}(q)$ for $q > 1$, odd prime $p \ge 5$, and $M \ge 4$. -/
theorem dispZero_pos {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {M : ℕ} (hM : 4 ≤ M) :
    0 < dispZero q p M := by
  rw [dispZero_def]
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hK := curvatureTrunc_pos hq hp hp5 hM
  positivity

/-- Convergence $K_M(q, p) \to K(q, p)$ as $M \to \infty$ for $q > 1$. -/
theorem tendsto_curvatureTrunc {q : ℝ} (hq : 1 < q) (p : ℕ) :
    Tendsto (fun M ↦ curvatureTrunc q p M) atTop (𝓝 (curvatureK q p)) := by
  let f : ℕ → ℝ := fun i ↦
    if i < 2 then 0 else q ^ (-(i : ℝ)) * iteratedDeriv 2 (fun x ↦ phiReal x i) (p : ℝ)
  have hf_sum : Summable f := summable_iteratedDeriv_rawSumReal_term hq 2 (p : ℝ)
  have hlim : Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1), f i) atTop (𝓝 (∑' i, f i)) :=
    (hf_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have heq : ∀ᶠ M : ℕ in atTop,
      ∑ i ∈ Finset.range (M + 1), f i =
        ∑ i ∈ Finset.Icc 2 M, q ^ (-(i : ℝ)) * iteratedDeriv 2 (fun x ↦ phiReal x i) (p : ℝ) := by
    refine eventually_atTop.mpr ⟨2, fun M hM ↦ ?_⟩
    have hsub : Finset.Icc 2 M ⊆ Finset.range (M + 1) := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub (fun i hi hni ↦ by
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hni
      dsimp [f]; rw [ite_eq_left (by omega)])]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi; dsimp [f]; rw [ite_eq_right (by omega)]
  have hfull : Tendsto (fun M : ℕ ↦ (1 / 2) *
      ((∑ i ∈ Finset.Icc 2 M,
          q ^ (-(i : ℝ)) * iteratedDeriv 2 (fun x ↦ phiReal x i) (p : ℝ)) -
        q ^ (-(p : ℝ)) * (Real.log q) ^ 2))
      atTop (𝓝 ((1 / 2) * ((∑' i, f i) - q ^ (-(p : ℝ)) * (Real.log q) ^ 2))) :=
    ((hlim.congr' heq).sub_const _).const_mul _
  simpa only [curvatureTrunc_def, curvatureK_def] using hfull

/-- Convergence $\Delta_p^{(0)}(q) \to \frac{\log q}{K(q, p)} q^{-p}$ as $M \to \infty$ for $q > 1$
and odd primes $p \ge 5$. -/
theorem tendsto_dispZero {q : ℝ} (hq : 1 < q) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Tendsto (fun M ↦ dispZero q p M) atTop
      (𝓝 ((Real.log q / curvatureK q p) * q ^ (-(p : ℝ)))) := by
  have hdiv : Tendsto (fun M ↦ Real.log q / curvatureTrunc q p M) atTop
      (𝓝 (Real.log q / curvatureK q p)) :=
    tendsto_const_nhds.div (tendsto_curvatureTrunc hq p) (curvatureK_pos hq hp hp5).ne'
  simpa [dispZero_def] using hdiv.mul_const (q ^ (-(p : ℝ)))

end Papers.arxiv_2509_12297
