module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewook J. Suh, Shiqian Ma, "An Adaptive
   and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization",
   arXiv:2505.11670, https://arxiv.org/abs/2505.11670v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# AdaNAG Weight Sequences, Monotonicity, and Explicit Numerical Bounds

Formalizes the AdaNAG parameter sequences $\theta_k$, $\alpha_k$, $\tilde{\alpha}_0$, $A_k$,
$B_k$, and $\bar{\epsilon}_N$ from Sections 3–4 and Appendix B
(`main_body/3_adanag.tex`, `main_body/4_convergence_analysis.tex`,
`appendix/appendix_sec4_adanag_additional.tex`) of Suh and Ma (`arXiv:2505.11670v1`),
bridging $\theta_k$ directly to the canonical `TauCeti.nesterovWeight`.

## Main declarations

* `Papers.arxiv_2505_11670.thetaSeq`: alias of `TauCeti.nesterovWeight`.
* `Papers.arxiv_2505_11670.alphaTilde0`, `Papers.arxiv_2505_11670.alphaSeq`:
  AdaNAG step-ratio weights $\tilde{\alpha}_0$ and $\alpha_k$ (`eq:theta`).
* `Papers.arxiv_2505_11670.adaNAGA`, `Papers.arxiv_2505_11670.adaNAGB`,
  `Papers.arxiv_2505_11670.adaNAGConst`, `Papers.arxiv_2505_11670.adaNAGR0`:
  Lyapunov weights $A_k$, $B_k$ and step-size constants (`eq:A_B_AdaNAG`,
  `lemma:stepsize_lowerbound`).
* `Papers.arxiv_2505_11670.barEpsilon`: relaxation threshold $\bar{\epsilon}_N$
  (`eq:epsilon_bar`).
* Monotonicity, asymptotic limits (`lem:theta_properties`), step-coefficient inequalities
  (`adaNAG_step_coeff_mono`), and verified rational enclosures for `Table 6`.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset Topology

namespace Papers.arxiv_2505_11670

/-! ### Canonical Nesterov sequence `thetaSeq` and `alphaSeq` -/

/-- The AdaNAG sequence `θ_k` from `eq:theta`, equal to `TauCeti.nesterovWeight`. -/
def thetaSeq : ℕ → ℝ := TauCeti.nesterovWeight

/-- Definitional unfolding of `thetaSeq`. -/
theorem thetaSeq_def : thetaSeq = TauCeti.nesterovWeight := by rfl

/-- `thetaSeq 0 = 1`. -/
@[simp]
theorem thetaSeq_zero : thetaSeq 0 = 1 := TauCeti.nesterovWeight_zero

/-- Recurrence `thetaSeq (k + 1) = (1 + √(1 + 4 * thetaSeq k ^ 2)) / 2`. -/
@[simp]
theorem thetaSeq_succ (k : ℕ) :
    thetaSeq (k + 1) = (1 + Real.sqrt (1 + 4 * thetaSeq k ^ 2)) / 2 :=
  TauCeti.nesterovWeight_succ k

/-- Exact quadratic identity `thetaSeq (k + 1) * (thetaSeq (k + 1) - 1) = thetaSeq k ^ 2`
(`eq:theta_motivation`). -/
theorem thetaSeq_mul_sub_one (k : ℕ) :
    thetaSeq (k + 1) * (thetaSeq (k + 1) - 1) = thetaSeq k ^ 2 := by
  have h : thetaSeq (k + 1) ^ 2 - thetaSeq (k + 1) = thetaSeq k ^ 2 :=
    TauCeti.nesterovWeight_sq_sub k
  linarith [show thetaSeq (k + 1) * (thetaSeq (k + 1) - 1) =
    thetaSeq (k + 1) ^ 2 - thetaSeq (k + 1) by ring]

/-- Lower bound `((k : ℝ) + 2) / 2 ≤ thetaSeq k` (`lem:theta_properties`). -/
theorem half_add_two_le_thetaSeq (k : ℕ) : ((k : ℝ) + 2) / 2 ≤ thetaSeq k :=
  TauCeti.half_add_two_le_nesterovWeight k

/-- `1 ≤ thetaSeq k` for all `k`. -/
theorem one_le_thetaSeq (k : ℕ) : 1 ≤ thetaSeq k :=
  TauCeti.one_le_nesterovWeight k

/-- `0 < thetaSeq k` for all `k`. -/
theorem thetaSeq_pos (k : ℕ) : 0 < thetaSeq k :=
  TauCeti.nesterovWeight_pos k

/-- `thetaSeq` is strictly increasing (`lem:theta_properties`). -/
theorem thetaSeq_strictMono : StrictMono thetaSeq :=
  TauCeti.nesterovWeight_strictMono

/-- `1 < thetaSeq k` for all `k ≥ 1`. -/
theorem one_lt_thetaSeq_of_pos {k : ℕ} (hk : 1 ≤ k) : 1 < thetaSeq k := by
  calc
    (1 : ℝ) = thetaSeq 0 := thetaSeq_zero.symm
    _ < thetaSeq k := thetaSeq_strictMono hk

/-- `thetaSeq k → +∞` as `k → ∞`. -/
theorem tendsto_thetaSeq_atTop : Tendsto thetaSeq atTop atTop := by
  refine tendsto_atTop_mono half_add_two_le_thetaSeq ?_
  have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop := hnat.atTop_add tendsto_const_nhds
  exact Tendsto.atTop_div_const (by norm_num) hadd

/-- Auxiliary `(1 - 1 / thetaSeq (k + 2)) / 2`, giving `alphaTilde0` at `k = 0` and
`alphaSeq k` for `k ≥ 1`. -/
def alphaPos (k : ℕ) : ℝ := (1 - 1 / thetaSeq (k + 2)) / 2

/-- Definitional unfolding of `alphaPos`. -/
theorem alphaPos_def (k : ℕ) : alphaPos k = (1 - 1 / thetaSeq (k + 2)) / 2 := by rfl

/-- `tilde{alpha}_0 = (1 - 1 / thetaSeq 2) / 2` from `eq:A_B_AdaNAG`. -/
def alphaTilde0 : ℝ := alphaPos 0

/-- Definitional unfolding of `alphaTilde0`. -/
theorem alphaTilde0_def : alphaTilde0 = (1 - 1 / thetaSeq 2) / 2 := by rfl

/-- AdaNAG parameter `alpha_k` from `eq:theta`. -/
def alphaSeq : ℕ → ℝ
  | 0 => (2 * thetaSeq 2 / (thetaSeq 2 - 1)) *
      (1 / alphaPos 3 + 1 / alphaPos 2 ^ 2 - 1 / alphaPos 1)⁻¹
  | k + 1 => alphaPos (k + 1)

/-- At `k + 1`, `alphaSeq (k + 1) = (1 - 1 / thetaSeq (k + 3)) / 2`. -/
@[simp]
theorem alphaSeq_succ (k : ℕ) : alphaSeq (k + 1) = (1 - 1 / thetaSeq (k + 3)) / 2 := by rfl

/-- Unfolding `alphaSeq 0` in terms of `alphaSeq 1, 2, 3`. -/
theorem alphaSeq_zero_eq :
    alphaSeq 0 = (2 * thetaSeq 2 / (thetaSeq 2 - 1)) *
      (1 / alphaSeq 3 + 1 / alphaSeq 2 ^ 2 - 1 / alphaSeq 1)⁻¹ := by rfl

/-- `alphaPos` is strictly increasing. -/
theorem alphaPos_strictMono : StrictMono alphaPos := by
  intro m n hmn
  rw [alphaPos_def, alphaPos_def]
  have hm : 0 < thetaSeq (m + 2) := thetaSeq_pos _
  have hlt : thetaSeq (m + 2) < thetaSeq (n + 2) := thetaSeq_strictMono (by omega)
  have hinv : 1 / thetaSeq (n + 2) < 1 / thetaSeq (m + 2) := one_div_lt_one_div_of_lt hm hlt
  linarith

/-- `0 < alphaPos k` and `alphaPos k < 1 / 2` for all `k`. -/
theorem alphaPos_mem_Ioo (k : ℕ) : alphaPos k ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have h1 : 1 < thetaSeq (k + 2) := one_lt_thetaSeq_of_pos (by omega)
  have hpos : 0 < thetaSeq (k + 2) := by linarith
  have hdiv_lt : 1 / thetaSeq (k + 2) < 1 := (div_lt_one hpos).mpr h1
  have hdiv_pos : 0 < 1 / thetaSeq (k + 2) := one_div_pos.mpr hpos
  rw [alphaPos_def]
  exact ⟨by linarith, by linarith⟩

/-- For `k ≥ 1`, `alphaSeq k < 1 / 2` and `0 < alphaSeq k`. -/
theorem alphaSeq_succ_mem_Ioo (k : ℕ) : alphaSeq (k + 1) ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  alphaPos_mem_Ioo (k + 1)

/-- For `1 ≤ m ≤ n`, `alphaSeq m ≤ alphaSeq n` (`lem:theta_properties`). -/
theorem alphaSeq_mono_of_pos {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : alphaSeq m ≤ alphaSeq n := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact alphaPos_strictMono.monotone (by omega)

/-- `alphaSeq` converges to `1 / 2` (`lem:theta_properties`). -/
theorem tendsto_alphaSeq_half : Tendsto alphaSeq atTop (𝓝 (1 / 2 : ℝ)) := by
  have hshift : Tendsto (fun k : ℕ ↦ (1 - 1 / thetaSeq (k + 3)) / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / thetaSeq (k + 3)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_thetaSeq_atTop.comp (tendsto_add_atTop_nat 3))
    have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / thetaSeq (k + 3)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    simpa using hsub.div_const 2
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa [alphaSeq_succ] using hshift

/-! ### Explicit rational enclosures for `thetaSeq 1..5` and `Table 6` -/

private theorem sqrt_mem_Ioo {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h1 : a ^ 2 < x) (h2 : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b :=
  ⟨(Real.lt_sqrt ha).mpr h1, Real.sqrt_lt' hb |>.mpr h2⟩

/-- Tight rational bounds on `thetaSeq 1`. -/
theorem thetaSeq_one_bounds : (1.61803398 : ℝ) < thetaSeq 1 ∧ thetaSeq 1 < 1.61803400 := by
  have hs := sqrt_mem_Ioo (a := 2.23606796) (b := 2.23606800) (x := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [thetaSeq_succ, thetaSeq_zero]
  have h5 : 1 + 4 * (1 : ℝ) ^ 2 = 5 := by norm_num
  rw [h5]
  constructor <;> linarith

/-- Tight rational bounds on `thetaSeq 2`. -/
theorem thetaSeq_two_bounds : (2.19352707 : ℝ) < thetaSeq 2 ∧ thetaSeq 2 < 2.19352711 := by
  obtain ⟨hl, hu⟩ := thetaSeq_one_bounds
  have hrad_l : (3.38705414 : ℝ) ^ 2 < 1 + 4 * thetaSeq 1 ^ 2 := by nlinarith
  have hrad_u : 1 + 4 * thetaSeq 1 ^ 2 < (3.38705422 : ℝ) ^ 2 := by nlinarith
  have hs := sqrt_mem_Ioo (by norm_num) (by norm_num) hrad_l hrad_u
  rw [thetaSeq_succ]
  constructor <;> linarith

/-- Tight rational bounds on `thetaSeq 3`. -/
theorem thetaSeq_three_bounds : (2.74979132 : ℝ) < thetaSeq 3 ∧ thetaSeq 3 < 2.74979138 := by
  obtain ⟨hl, hu⟩ := thetaSeq_two_bounds
  have hrad_l : (4.49958264 : ℝ) ^ 2 < 1 + 4 * thetaSeq 2 ^ 2 := by nlinarith
  have hrad_u : 1 + 4 * thetaSeq 2 ^ 2 < (4.49958276 : ℝ) ^ 2 := by nlinarith
  have hs := sqrt_mem_Ioo (by norm_num) (by norm_num) hrad_l hrad_u
  rw [thetaSeq_succ]
  constructor <;> linarith

/-- Tight rational bounds on `thetaSeq 4`. -/
theorem thetaSeq_four_bounds : (3.29487965 : ℝ) < thetaSeq 4 ∧ thetaSeq 4 < 3.29487975 := by
  obtain ⟨hl, hu⟩ := thetaSeq_three_bounds
  have hrad_l : (5.58975930 : ℝ) ^ 2 < 1 + 4 * thetaSeq 3 ^ 2 := by nlinarith
  have hrad_u : 1 + 4 * thetaSeq 3 ^ 2 < (5.58975950 : ℝ) ^ 2 := by nlinarith
  have hs := sqrt_mem_Ioo (by norm_num) (by norm_num) hrad_l hrad_u
  rw [thetaSeq_succ]
  constructor <;> linarith

/-- Tight rational bounds on `thetaSeq 5`. -/
theorem thetaSeq_five_bounds : (3.83260135 : ℝ) < thetaSeq 5 ∧ thetaSeq 5 < 3.83260150 := by
  obtain ⟨hl, hu⟩ := thetaSeq_four_bounds
  have hrad_l : (6.66520270 : ℝ) ^ 2 < 1 + 4 * thetaSeq 4 ^ 2 := by nlinarith
  have hrad_u : 1 + 4 * thetaSeq 4 ^ 2 < (6.66520300 : ℝ) ^ 2 := by nlinarith
  have hs := sqrt_mem_Ioo (by norm_num) (by norm_num) hrad_l hrad_u
  rw [thetaSeq_succ]
  constructor <;> linarith

/-- Rational enclosure `0.272056 < alphaTilde0 < 0.272057`. -/
theorem alphaTilde0_bounds : (0.272056 : ℝ) < alphaTilde0 ∧ alphaTilde0 < 0.272057 := by
  obtain ⟨hl, hu⟩ := thetaSeq_two_bounds
  rw [alphaTilde0_def]
  have h1 : 1 / thetaSeq 2 < 1 / (2.19352707 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hl
  have h2 : 1 / (2.19352711 : ℝ) < 1 / thetaSeq 2 := one_div_lt_one_div_of_lt (by linarith) hu
  constructor <;> linarith

/-- Rational enclosure `0.31816799 < alphaSeq 1 < 0.31816805`. -/
theorem alphaSeq_one_bounds : (0.31816799 : ℝ) < alphaSeq 1 ∧ alphaSeq 1 < 0.31816805 := by
  obtain ⟨hl, hu⟩ := thetaSeq_three_bounds
  rw [alphaSeq_succ]
  have h1 : 1 / thetaSeq 3 < 1 / (2.74979132 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hl
  have h2 : 1 / (2.74979138 : ℝ) < 1 / thetaSeq 3 := one_div_lt_one_div_of_lt (by linarith) hu
  constructor <;> linarith

/-- Rational enclosure `0.34824937 < alphaSeq 2 < 0.34824941`. -/
theorem alphaSeq_two_bounds : (0.34824937 : ℝ) < alphaSeq 2 ∧ alphaSeq 2 < 0.34824941 := by
  obtain ⟨hl, hu⟩ := thetaSeq_four_bounds
  rw [alphaSeq_succ]
  have h1 : 1 / thetaSeq 4 < 1 / (3.29487965 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hl
  have h2 : 1 / (3.29487975 : ℝ) < 1 / thetaSeq 4 := one_div_lt_one_div_of_lt (by linarith) hu
  constructor <;> linarith

/-- Rational enclosure `0.36954029 < alphaSeq 3 < 0.36954033`. -/
theorem alphaSeq_three_bounds : (0.36954029 : ℝ) < alphaSeq 3 ∧ alphaSeq 3 < 0.36954033 := by
  obtain ⟨hl, hu⟩ := thetaSeq_five_bounds
  rw [alphaSeq_succ]
  have h1 : 1 / thetaSeq 5 < 1 / (3.83260135 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) hl
  have h2 : 1 / (3.83260150 : ℝ) < 1 / thetaSeq 5 := one_div_lt_one_div_of_lt (by linarith) hu
  constructor <;> linarith

/-- Tight rational enclosure `0.4707241 < alphaSeq 0 < 0.4707248`. -/
theorem alphaSeq_zero_bounds : (0.4707241 : ℝ) < alphaSeq 0 ∧ alphaSeq 0 < 0.4707248 := by
  obtain ⟨ht2l, ht2u⟩ := thetaSeq_two_bounds
  obtain ⟨ha1l, ha1u⟩ := alphaSeq_one_bounds
  obtain ⟨ha2l, ha2u⟩ := alphaSeq_two_bounds
  obtain ⟨ha3l, ha3u⟩ := alphaSeq_three_bounds
  rw [alphaSeq_zero_eq]
  have hnum_l : (2 * 2.19352707 : ℝ) / (2.19352711 - 1) < 2 * thetaSeq 2 / (thetaSeq 2 - 1) := by
    have hp1 : 0 < thetaSeq 2 - 1 := by linarith
    rw [div_lt_div_iff₀ (by norm_num) hp1]
    nlinarith
  have hnum_u : 2 * thetaSeq 2 / (thetaSeq 2 - 1) < (2 * 2.19352711 : ℝ) / (2.19352707 - 1) := by
    have hp1 : 0 < thetaSeq 2 - 1 := by linarith
    rw [div_lt_div_iff₀ hp1 (by norm_num)]
    nlinarith
  have hinv3_l : 1 / (0.36954033 : ℝ) < 1 / alphaSeq 3 :=
    one_div_lt_one_div_of_lt (by linarith) ha3u
  have hinv3_u : 1 / alphaSeq 3 < 1 / (0.36954029 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) ha3l
  have ha2sq_l : (0.34824937 : ℝ) ^ 2 < alphaSeq 2 ^ 2 := by nlinarith
  have ha2sq_u : alphaSeq 2 ^ 2 < (0.34824941 : ℝ) ^ 2 := by nlinarith
  have hinv2_l : 1 / (0.34824941 : ℝ) ^ 2 < 1 / alphaSeq 2 ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) ha2sq_u
  have hinv2_u : 1 / alphaSeq 2 ^ 2 < 1 / (0.34824937 : ℝ) ^ 2 :=
    one_div_lt_one_div_of_lt (by norm_num) ha2sq_l
  have hinv1_l : 1 / (0.31816805 : ℝ) < 1 / alphaSeq 1 :=
    one_div_lt_one_div_of_lt (by linarith) ha1u
  have hinv1_u : 1 / alphaSeq 1 < 1 / (0.31816799 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) ha1l
  set D : ℝ := 1 / alphaSeq 3 + 1 / alphaSeq 2 ^ 2 - 1 / alphaSeq 1
  have hD_l : (7.808612 : ℝ) < D := by
    have hc : (7.808612 : ℝ) <
        1 / 0.36954033 + 1 / (0.34824941 : ℝ) ^ 2 - 1 / 0.31816799 := by norm_num
    have hd : 1 / (0.36954033 : ℝ) + 1 / (0.34824941 : ℝ) ^ 2 - 1 / 0.31816799 < D :=
      sub_lt_sub (add_lt_add hinv3_l hinv2_l) hinv1_u
    exact hc.trans hd
  have hD_u : D < 7.808617 := by
    have hc : 1 / (0.36954029 : ℝ) + 1 / (0.34824937 : ℝ) ^ 2 - 1 / 0.31816805 <
        (7.808617 : ℝ) := by norm_num
    have hd : D < 1 / (0.36954029 : ℝ) + 1 / (0.34824937 : ℝ) ^ 2 - 1 / 0.31816805 :=
      sub_lt_sub (add_lt_add hinv3_u hinv2_u) hinv1_l
    exact hd.trans hc
  have hDinv_l : (7.808617 : ℝ)⁻¹ < D⁻¹ := inv_strictAnti₀ (by linarith) hD_u
  have hDinv_u : D⁻¹ < (7.808612 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hD_l
  constructor
  · have hmul : ((2 * 2.19352707 : ℝ) / (2.19352711 - 1)) * (7.808617 : ℝ)⁻¹ <
        (2 * thetaSeq 2 / (thetaSeq 2 - 1)) * D⁻¹ := by
      exact mul_lt_mul' hnum_l.le hDinv_l (by norm_num) (by positivity)
    have hc : (0.4707241 : ℝ) < ((2 * 2.19352707 : ℝ) / (2.19352711 - 1)) * (7.808617 : ℝ)⁻¹ := by
      norm_num
    exact hc.trans hmul
  · have hmul : (2 * thetaSeq 2 / (thetaSeq 2 - 1)) * D⁻¹ <
        ((2 * 2.19352711 : ℝ) / (2.19352707 - 1)) * (7.808612 : ℝ)⁻¹ := by
      exact mul_lt_mul' hnum_u.le hDinv_u (inv_pos.mpr (by linarith)).le (by linarith)
    have hc : ((2 * 2.19352711 : ℝ) / (2.19352707 - 1)) * (7.808612 : ℝ)⁻¹ <
        (0.4707248 : ℝ) := by norm_num
    exact hmul.trans hc

/-- Positivity `0 < alphaSeq k` for every `k : ℕ`. -/
theorem alphaSeq_pos (k : ℕ) : 0 < alphaSeq k := by
  cases k with
  | zero => exact lt_trans (by norm_num) alphaSeq_zero_bounds.1
  | succ m => exact (alphaSeq_succ_mem_Ioo m).1

/-- Upper bound `alphaSeq k < 1 / 2` for every `k : ℕ`. -/
theorem alphaSeq_lt_half (k : ℕ) : alphaSeq k < 1 / 2 := by
  cases k with
  | zero => exact lt_trans alphaSeq_zero_bounds.2 (by norm_num)
  | succ m => exact (alphaSeq_succ_mem_Ioo m).2

/-- Strict comparison `alphaTilde0 < alphaSeq 0`. -/
theorem alphaTilde0_lt_alphaSeq_zero : alphaTilde0 < alphaSeq 0 :=
  lt_trans alphaTilde0_bounds.2 (lt_trans (by norm_num) alphaSeq_zero_bounds.1)

/-! ### Lyapunov weights `A_k`, `B_k` and step-size constants -/

/-- Step-size constant `C := α₂² α₃ / (α₃ + α₂²)` from `lemma:stepsize_lowerbound`. -/
def adaNAGConst : ℝ := alphaSeq 2 ^ 2 * alphaSeq 3 / (alphaSeq 3 + alphaSeq 2 ^ 2)

/-- Definitional unfolding of `adaNAGConst`. -/
theorem adaNAGConst_def :
    adaNAGConst = alphaSeq 2 ^ 2 * alphaSeq 3 / (alphaSeq 3 + alphaSeq 2 ^ 2) := by rfl

/-- Rational enclosure `0.09131076 < adaNAGConst < 0.09131083`. -/
theorem adaNAGConst_bounds : (0.09131076 : ℝ) < adaNAGConst ∧ adaNAGConst < 0.09131083 := by
  obtain ⟨ha2l, ha2u⟩ := alphaSeq_two_bounds
  obtain ⟨ha3l, ha3u⟩ := alphaSeq_three_bounds
  rw [adaNAGConst_def]
  have hsq_l : (0.34824937 : ℝ) ^ 2 < alphaSeq 2 ^ 2 := by nlinarith
  have hsq_u : alphaSeq 2 ^ 2 < (0.34824941 : ℝ) ^ 2 := by nlinarith
  have h1 : (0.34824937 : ℝ) ^ 2 * 0.36954029 / (0.36954033 + 0.34824941 ^ 2) <
      alphaSeq 2 ^ 2 * alphaSeq 3 / (alphaSeq 3 + alphaSeq 2 ^ 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h2 : alphaSeq 2 ^ 2 * alphaSeq 3 / (alphaSeq 3 + alphaSeq 2 ^ 2) <
      (0.34824941 : ℝ) ^ 2 * 0.36954033 / (0.36954029 + 0.34824937 ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hc1 : (0.09131076 : ℝ) <
      (0.34824937 : ℝ) ^ 2 * 0.36954029 / (0.36954033 + 0.34824941 ^ 2) := by norm_num
  have hc2 : (0.34824941 : ℝ) ^ 2 * 0.36954033 / (0.36954029 + 0.34824937 ^ 2) <
      (0.09131083 : ℝ) := by norm_num
  exact ⟨hc1.trans h1, h2.trans hc2⟩

/-- `0 < adaNAGConst`. -/
theorem adaNAGConst_pos : 0 < adaNAGConst := lt_trans (by norm_num) adaNAGConst_bounds.1

/-- `adaNAGConst < 1` (used in `prop:adanag_gradient_norm`). -/
theorem adaNAGConst_lt_one : adaNAGConst < 1 := lt_trans adaNAGConst_bounds.2 (by norm_num)

/-- `1 / (2 * adaNAGConst) < 5.5` (used in `thm:main_tight` and `thm:adanag_local_smooth`). -/
theorem one_div_two_mul_adaNAGConst_lt : 1 / (2 * adaNAGConst) < 5.5 := by
  have h : 0.09131076 < adaNAGConst := adaNAGConst_bounds.1
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- `1 / adaNAGConst ^ 2 < 120` (used in `thm:main_tight` and `thm:adanag_local_smooth`). -/
theorem one_div_adaNAGConst_sq_lt : 1 / adaNAGConst ^ 2 < 120 := by
  have h : 0.09131076 < adaNAGConst := adaNAGConst_bounds.1
  have hsq : (0.09131076 : ℝ) ^ 2 < adaNAGConst ^ 2 := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Initial step ratio `r₀` from `lemma:stepsize_lowerbound`. -/
def adaNAGR0 : ℝ :=
  (thetaSeq 3 * (thetaSeq 3 - 1) / thetaSeq 2) * (1 / alphaSeq 0) * adaNAGConst

/-- Definitional unfolding of `adaNAGR0`. -/
theorem adaNAGR0_def :
    adaNAGR0 = (thetaSeq 3 * (thetaSeq 3 - 1) / thetaSeq 2) * (1 / alphaSeq 0) * adaNAGConst :=
  by rfl

/-- `0.42549 < adaNAGR0 < 0.4255` (`r₀ ≈ 0.4254988 < 0.4255`). -/
theorem adaNAGR0_bounds : (0.42549 : ℝ) < adaNAGR0 ∧ adaNAGR0 < 0.4255 := by
  obtain ⟨ht2l, ht2u⟩ := thetaSeq_two_bounds
  obtain ⟨ha0l, ha0u⟩ := alphaSeq_zero_bounds
  obtain ⟨hCl, hCu⟩ := adaNAGConst_bounds
  rw [adaNAGR0_def, thetaSeq_mul_sub_one 2]
  have hsq : thetaSeq 2 ^ 2 / thetaSeq 2 = thetaSeq 2 := by
    have hp : thetaSeq 2 ≠ 0 := (thetaSeq_pos 2).ne'
    field_simp [hp]
  rw [hsq]
  have hinv_l : (1 / 0.4707248 : ℝ) < 1 / alphaSeq 0 := one_div_lt_one_div_of_lt (by linarith) ha0u
  have hinv_u : 1 / alphaSeq 0 < (1 / 0.4707241 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) ha0l
  have h1 : (2.19352707 : ℝ) * (1 / 0.4707248) * 0.09131076 <
      thetaSeq 2 * (1 / alphaSeq 0) * adaNAGConst := by
    gcongr
  have h2 : thetaSeq 2 * (1 / alphaSeq 0) * adaNAGConst <
      (2.19352711 : ℝ) * (1 / 0.4707241) * 0.09131083 := by
    gcongr
  have hc1 : (0.42549 : ℝ) < (2.19352707 : ℝ) * (1 / 0.4707248) * 0.09131076 := by norm_num
  have hc2 : (2.19352711 : ℝ) * (1 / 0.4707241) * 0.09131083 < (0.4255 : ℝ) := by norm_num
  exact ⟨hc1.trans h1, h2.trans hc2⟩

/-- `0 < adaNAGR0`. -/
theorem adaNAGR0_pos : 0 < adaNAGR0 := lt_trans (by norm_num) adaNAGR0_bounds.1

/-- `adaNAGR0 < 0.4255`. -/
theorem adaNAGR0_lt : adaNAGR0 < 0.4255 := adaNAGR0_bounds.2

/-- First-step shrinking factor `(α₀ / α₁) * (θ₂ / (θ₃ (θ₃ - 1))) < 1` (`≈ 0.6745`), used to
prove `s₁ < s₀` in `lem:theta_properties`. -/
theorem adaNAG_step0_ratio_lt_one :
    (alphaSeq 0 / alphaSeq 1) * (thetaSeq 2 / (thetaSeq 3 * (thetaSeq 3 - 1))) < 1 := by
  obtain ⟨ht2l, _⟩ := thetaSeq_two_bounds
  obtain ⟨_, ha0u⟩ := alphaSeq_zero_bounds
  obtain ⟨ha1l, _⟩ := alphaSeq_one_bounds
  rw [thetaSeq_mul_sub_one 2]
  have hth : thetaSeq 2 / thetaSeq 2 ^ 2 = 1 / thetaSeq 2 := by
    have hp : thetaSeq 2 ≠ 0 := (thetaSeq_pos 2).ne'
    field_simp [hp]
  rw [hth]
  have h1 : alphaSeq 0 / alphaSeq 1 < (0.4707248 : ℝ) / 0.31816799 := by
    rw [div_lt_div_iff₀ (alphaSeq_pos 1) (by norm_num)]
    nlinarith
  have h2 : 1 / thetaSeq 2 < 1 / (2.19352707 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) ht2l
  have hmul : (alphaSeq 0 / alphaSeq 1) * (1 / thetaSeq 2) <
      ((0.4707248 : ℝ) / 0.31816799) * (1 / 2.19352707) := by
    gcongr
  have hc : ((0.4707248 : ℝ) / 0.31816799) * (1 / 2.19352707) < (1 : ℝ) := by norm_num
  exact hmul.trans hc

/-- Rounded coefficient upper bound for repaired `thm:main_tight` with `s₀ = 0.4255 / L₀`:
`(0.4255)² * α₀ * (tilde{α}_0 + α₀) * θ₂² < 0.31`. -/
theorem adaNAG_c1_lt :
    ((0.4255 : ℝ) ^ 2 * alphaSeq 0 * (alphaTilde0 + alphaSeq 0) * thetaSeq 2 ^ 2) < 0.31 := by
  obtain ⟨_, ht2u⟩ := thetaSeq_two_bounds
  obtain ⟨_, hat0u⟩ := alphaTilde0_bounds
  obtain ⟨_, ha0u⟩ := alphaSeq_zero_bounds
  have hsum : alphaTilde0 + alphaSeq 0 < 0.272057 + 0.4707248 := by linarith
  have hsq : thetaSeq 2 ^ 2 < (2.19352711 : ℝ) ^ 2 := by nlinarith
  have hmul :
      (0.4255 : ℝ) ^ 2 * alphaSeq 0 * (alphaTilde0 + alphaSeq 0) * thetaSeq 2 ^ 2 <
        (0.4255 : ℝ) ^ 2 * 0.4707248 * (0.272057 + 0.4707248) * (2.19352711 : ℝ) ^ 2 := by
    have h0 : 0 < alphaSeq 0 := alphaSeq_pos 0
    have hs0 : 0 < alphaTilde0 + alphaSeq 0 := by linarith [(alphaPos_mem_Ioo 0).1]
    have ht0 : 0 < thetaSeq 2 ^ 2 := sq_pos_of_pos (thetaSeq_pos 2)
    gcongr
  have hc : (0.4255 : ℝ) ^ 2 * 0.4707248 * (0.272057 + 0.4707248) * (2.19352711 : ℝ) ^ 2 <
      (0.31 : ℝ) := by norm_num
  exact hmul.trans hc

/-- Rounded cross-term lower bound for repaired `thm:main_tight`:
`0.31 * 1.4 < 0.4255 * α₀ * θ₂`. -/
theorem adaNAG_c1c2_gt :
    (0.31 : ℝ) * 1.4 < (0.4255 : ℝ) * alphaSeq 0 * thetaSeq 2 := by
  obtain ⟨ht2l, _⟩ := thetaSeq_two_bounds
  obtain ⟨ha0l, _⟩ := alphaSeq_zero_bounds
  have hmul : (0.4255 : ℝ) * 0.4707241 * 2.19352707 < (0.4255 : ℝ) * alphaSeq 0 * thetaSeq 2 := by
    gcongr
  have hc : (0.31 : ℝ) * 1.4 < (0.4255 : ℝ) * 0.4707241 * 2.19352707 := by norm_num
  exact hc.trans hmul

/-- Lyapunov sequence `A_k = α_{k+1} θ_{k+3} (θ_{k+3} - 1)` from `eq:A_B_AdaNAG`. -/
def adaNAGA (k : ℕ) : ℝ := alphaSeq (k + 1) * thetaSeq (k + 3) * (thetaSeq (k + 3) - 1)

/-- Definitional unfolding of `adaNAGA`. -/
theorem adaNAGA_def (k : ℕ) :
    adaNAGA k = alphaSeq (k + 1) * thetaSeq (k + 3) * (thetaSeq (k + 3) - 1) := by rfl

/-- Equivalent form `adaNAGA k = alphaSeq (k + 1) * thetaSeq (k + 2) ^ 2`. -/
theorem adaNAGA_eq (k : ℕ) : adaNAGA k = alphaSeq (k + 1) * thetaSeq (k + 2) ^ 2 := by
  rw [adaNAGA_def, mul_assoc, thetaSeq_mul_sub_one (k + 2)]

/-- `0 < adaNAGA k` for all `k`. -/
theorem adaNAGA_pos (k : ℕ) : 0 < adaNAGA k := by
  rw [adaNAGA_eq]
  exact mul_pos (alphaSeq_pos (k + 1)) (sq_pos_of_pos (thetaSeq_pos (k + 2)))

/-- Lyapunov sequence `B_k` from `eq:A_B_AdaNAG`. -/
def adaNAGB : ℕ → ℝ
  | 0 => alphaTilde0 * alphaSeq 0 * thetaSeq 2 ^ 2
  | k + 1 => alphaSeq (k + 1) ^ 2 * thetaSeq (k + 3) ^ 2

/-- At `k = 0`, `adaNAGB 0 = alphaTilde0 * alphaSeq 0 * thetaSeq 2 ^ 2`. -/
@[simp]
theorem adaNAGB_zero : adaNAGB 0 = alphaTilde0 * alphaSeq 0 * thetaSeq 2 ^ 2 := by rfl

/-- At `k + 1`, `adaNAGB (k + 1) = alphaSeq (k + 1) ^ 2 * thetaSeq (k + 3) ^ 2`. -/
@[simp]
theorem adaNAGB_succ (k : ℕ) :
    adaNAGB (k + 1) = alphaSeq (k + 1) ^ 2 * thetaSeq (k + 3) ^ 2 := by rfl

/-- `0 < adaNAGB k` for all `k`. -/
theorem adaNAGB_pos (k : ℕ) : 0 < adaNAGB k := by
  cases k with
  | zero =>
    rw [adaNAGB_zero]
    have ht0 : 0 < alphaTilde0 := (alphaPos_mem_Ioo 0).1
    exact mul_pos (mul_pos ht0 (alphaSeq_pos 0)) (sq_pos_of_pos (thetaSeq_pos 2))
  | succ m =>
    rw [adaNAGB_succ]
    exact mul_pos (sq_pos_of_pos (alphaSeq_pos (m + 1))) (sq_pos_of_pos (thetaSeq_pos (m + 3)))

/-- Key identity `eq:AdaNAG_AB_1`:
`ρ_k = (B_{k+1} + α_{k+1}² θ_{k+3}²) / A_k = 1` for all `k ≥ 0`. -/
theorem adaNAG_rho_eq_one (k : ℕ) :
    (adaNAGB (k + 1) + alphaSeq (k + 1) ^ 2 * thetaSeq (k + 3) ^ 2) / adaNAGA k = 1 := by
  have ha_pos : alphaSeq (k + 1) ≠ 0 := (alphaSeq_pos (k + 1)).ne'
  have ht_pos : thetaSeq (k + 3) ≠ 0 := (thetaSeq_pos (k + 3)).ne'
  have ht1 : thetaSeq (k + 3) - 1 ≠ 0 := by
    have := one_lt_thetaSeq_of_pos (show 1 ≤ k + 3 by omega)
    linarith
  have hA : adaNAGA k = alphaSeq (k + 1) * thetaSeq (k + 3) * (thetaSeq (k + 3) - 1) := by rfl
  have hB : adaNAGB (k + 1) = alphaSeq (k + 1) ^ 2 * thetaSeq (k + 3) ^ 2 := by rfl
  have hrel : 2 * alphaSeq (k + 1) = 1 - 1 / thetaSeq (k + 3) := by
    rw [alphaSeq_succ]
    ring
  have hnum : adaNAGB (k + 1) + alphaSeq (k + 1) ^ 2 * thetaSeq (k + 3) ^ 2 =
      2 * alphaSeq (k + 1) ^ 2 * thetaSeq (k + 3) ^ 2 := by
    rw [hB]
    ring
  rw [hnum, hA]
  have h2 : 2 * alphaSeq (k + 1) * thetaSeq (k + 3) = thetaSeq (k + 3) - 1 := by
    calc
      2 * alphaSeq (k + 1) * thetaSeq (k + 3)
          = (1 - 1 / thetaSeq (k + 3)) * thetaSeq (k + 3) := by rw [hrel]
      _ = thetaSeq (k + 3) - 1 := by field_simp [ht_pos]
  rw [div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero ha_pos ht_pos) ht1)]
  calc
    2 * alphaSeq (k + 1) ^ 2 * thetaSeq (k + 3) ^ 2
        = alphaSeq (k + 1) * thetaSeq (k + 3) * (2 * alphaSeq (k + 1) * thetaSeq (k + 3)) := by
          ring
    _ = alphaSeq (k + 1) * thetaSeq (k + 3) * (thetaSeq (k + 3) - 1) := by rw [h2]

/-- Algebraic step bound for `ineq:AdaNAG_generalized_stepsize-a`:
`α_{k+1} / α_{k+2} ≤ (A_k + α_{k+1} θ_{k+3}) / A_{k+1}`. -/
theorem adaNAG_alpha_ratio_le_A_ratio (k : ℕ) :
    alphaSeq (k + 1) / alphaSeq (k + 2) ≤
      (adaNAGA k + alphaSeq (k + 1) * thetaSeq (k + 3)) / adaNAGA (k + 1) := by
  have hid : adaNAGA k + alphaSeq (k + 1) * thetaSeq (k + 3) =
      alphaSeq (k + 1) * thetaSeq (k + 3) ^ 2 := by
    rw [adaNAGA_def]
    ring
  rw [hid, adaNAGA_eq (k + 1)]
  have ha2 : alphaSeq (k + 2) ≠ 0 := (alphaSeq_pos (k + 2)).ne'
  have ht3 : thetaSeq (k + 3) ≠ 0 := (thetaSeq_pos (k + 3)).ne'
  have h1 : alphaSeq (k + 1) / alphaSeq (k + 2) =
      (alphaSeq (k + 1) * thetaSeq (k + 3) ^ 2) / (alphaSeq (k + 2) * thetaSeq (k + 3) ^ 2) := by
    field_simp [ha2, ht3]
  rw [h1]

/-- For `k ≥ 1`, `adaNAGA k / adaNAGB k ≤ alphaSeq (k + 1) / alphaSeq k ^ 2`, giving
`(alphaSeq k ^ 2 / (alphaSeq (k + 1) + alphaSeq k ^ 2)) ≤ (adaNAGA k / adaNAGB k + 1)⁻¹`. -/
theorem adaNAG_step_coeff_le_of_succ (k : ℕ) :
    alphaSeq (k + 1) ^ 2 / (alphaSeq (k + 2) + alphaSeq (k + 1) ^ 2) ≤
      (adaNAGA (k + 1) / adaNAGB (k + 1) + 1)⁻¹ := by
  have hid : adaNAGA (k + 1) / adaNAGB (k + 1) =
      alphaSeq (k + 2) / alphaSeq (k + 1) ^ 2 := by
    rw [adaNAGA_eq (k + 1), adaNAGB_succ k]
    have ht : thetaSeq (k + 3) ≠ 0 := (thetaSeq_pos (k + 3)).ne'
    field_simp [ht]
  rw [hid]
  have ha1 : alphaSeq (k + 1) ≠ 0 := (alphaSeq_pos (k + 1)).ne'
  have ha2 : 0 < alphaSeq (k + 2) + alphaSeq (k + 1) ^ 2 := by
    have := alphaSeq_pos (k + 2)
    positivity
  have heq : (alphaSeq (k + 2) / alphaSeq (k + 1) ^ 2 + 1)⁻¹ =
      alphaSeq (k + 1) ^ 2 / (alphaSeq (k + 2) + alphaSeq (k + 1) ^ 2) := by
    field_simp [ha1, ha2.ne']
  rw [heq]

/-- At `k = 0`, `adaNAGConst / alphaSeq 1 = (adaNAGA 0 / adaNAGB 0 + 1)⁻¹`. -/
theorem adaNAG_step_coeff_zero_eq :
    adaNAGConst / alphaSeq 1 = (adaNAGA 0 / adaNAGB 0 + 1)⁻¹ := by
  have ha0 : alphaSeq 0 ≠ 0 := (alphaSeq_pos 0).ne'
  have ha1 : alphaSeq 1 ≠ 0 := (alphaSeq_pos 1).ne'
  have ha2 : alphaSeq 2 ≠ 0 := (alphaSeq_pos 2).ne'
  have ha3 : alphaSeq 3 ≠ 0 := (alphaSeq_pos 3).ne'
  have hth2 : thetaSeq 2 ≠ 0 := (thetaSeq_pos 2).ne'
  have hth2_sub : thetaSeq 2 - 1 ≠ 0 := by
    have := one_lt_thetaSeq_of_pos (show 1 ≤ 2 by omega)
    linarith
  have hat0_pos : 0 < alphaTilde0 := (alphaPos_mem_Ioo 0).1
  have hsum23 : alphaSeq 3 + alphaSeq 2 ^ 2 ≠ 0 := by
    have := alphaSeq_pos 3
    positivity
  have hden0 : 1 / alphaSeq 3 + 1 / alphaSeq 2 ^ 2 - 1 / alphaSeq 1 ≠ 0 := by
    obtain ⟨h1l, _⟩ := alphaSeq_one_bounds
    obtain ⟨_, h2u⟩ := alphaSeq_two_bounds
    obtain ⟨_, h3u⟩ := alphaSeq_three_bounds
    have h3 : 1 / (0.36954033 : ℝ) < 1 / alphaSeq 3 := one_div_lt_one_div_of_lt (by linarith) h3u
    have h2sq : alphaSeq 2 ^ 2 < (0.34824941 : ℝ) ^ 2 := by nlinarith
    have h2 : 1 / (0.34824941 : ℝ) ^ 2 < 1 / alphaSeq 2 ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) h2sq
    have h1 : 1 / alphaSeq 1 < 1 / (0.31816799 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) h1l
    have hc : (0 : ℝ) < 1 / 0.36954033 + 1 / (0.34824941 : ℝ) ^ 2 - 1 / 0.31816799 := by norm_num
    have hd : 1 / (0.36954033 : ℝ) + 1 / (0.34824941 : ℝ) ^ 2 - 1 / 0.31816799 <
        1 / alphaSeq 3 + 1 / alphaSeq 2 ^ 2 - 1 / alphaSeq 1 :=
      sub_lt_sub (add_lt_add h3 h2) h1
    exact (hc.trans hd).ne'
  have h_alpha0_inv : 1 / (alphaTilde0 * alphaSeq 0) =
      1 / alphaSeq 3 + 1 / alphaSeq 2 ^ 2 - 1 / alphaSeq 1 := by
    have ha0eq : alphaSeq 0 = (2 * thetaSeq 2 / (thetaSeq 2 - 1)) *
        (1 / alphaSeq 3 + 1 / alphaSeq 2 ^ 2 - 1 / alphaSeq 1)⁻¹ := alphaSeq_zero_eq
    have htilde_eq : alphaTilde0 = (thetaSeq 2 - 1) / (2 * thetaSeq 2) := by
      rw [alphaTilde0_def]
      field_simp [hth2]
    rw [ha0eq, htilde_eq]
    field_simp [hth2, hth2_sub, hden0]
  have hA0B0 : adaNAGA 0 / adaNAGB 0 =
      alphaSeq 1 / (alphaTilde0 * alphaSeq 0) := by
    rw [adaNAGA_eq 0, adaNAGB_zero]
    field_simp [hth2, ha0, hat0_pos.ne']
  have hcalc : adaNAGA 0 / adaNAGB 0 + 1 =
      alphaSeq 1 * (1 / alphaSeq 3 + 1 / alphaSeq 2 ^ 2) := by
    rw [hA0B0, show alphaSeq 1 / (alphaTilde0 * alphaSeq 0) =
      alphaSeq 1 * (1 / (alphaTilde0 * alphaSeq 0)) by ring, h_alpha0_inv]
    field_simp [ha1]
    ring
  rw [hcalc, adaNAGConst_def]
  field_simp [ha1, ha2, ha3, hsum23]
  rw [add_comm (alphaSeq 2 ^ 2)]
  exact (div_self hsum23).symm

/-! ### Monotonicity of `α_k² α_{k+1} / (α_{k+1} + α_k² (1 + ε))` and `barEpsilon` -/

/-- `thetaSeq k / thetaSeq (k + 1)` is strictly increasing in `k`. -/
theorem thetaSeq_ratio_strictMono :
    StrictMono (fun k : ℕ ↦ thetaSeq k / thetaSeq (k + 1)) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hk_pos : 0 < thetaSeq k := thetaSeq_pos k
  have hkp1_pos : 0 < thetaSeq (k + 1) := thetaSeq_pos (k + 1)
  have hinv_lt : thetaSeq (k + 2) / thetaSeq (k + 1) < thetaSeq (k + 1) / thetaSeq k := by
    have h1 : thetaSeq (k + 1) / thetaSeq k =
        (1 / (2 * thetaSeq k)) + Real.sqrt (1 / (4 * thetaSeq k ^ 2) + 1) := by
      rw [thetaSeq_succ k]
      have hsq : Real.sqrt (1 + 4 * thetaSeq k ^ 2) / (2 * thetaSeq k) =
          Real.sqrt ((1 + 4 * thetaSeq k ^ 2) / (4 * thetaSeq k ^ 2)) := by
        rw [Real.sqrt_div (by positivity), show 4 * thetaSeq k ^ 2 = (2 * thetaSeq k) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      calc
        (1 + Real.sqrt (1 + 4 * thetaSeq k ^ 2)) / 2 / thetaSeq k
            = 1 / (2 * thetaSeq k) +
              Real.sqrt (1 + 4 * thetaSeq k ^ 2) / (2 * thetaSeq k) := by ring
        _ = 1 / (2 * thetaSeq k) +
            Real.sqrt ((1 + 4 * thetaSeq k ^ 2) / (4 * thetaSeq k ^ 2)) := by rw [hsq]
        _ = 1 / (2 * thetaSeq k) + Real.sqrt (1 / (4 * thetaSeq k ^ 2) + 1) := by
            congr 2; field_simp [hk_pos.ne']
    have h2 : thetaSeq (k + 2) / thetaSeq (k + 1) =
        (1 / (2 * thetaSeq (k + 1))) + Real.sqrt (1 / (4 * thetaSeq (k + 1) ^ 2) + 1) := by
      rw [thetaSeq_succ (k + 1)]
      have hsq : Real.sqrt (1 + 4 * thetaSeq (k + 1) ^ 2) / (2 * thetaSeq (k + 1)) =
          Real.sqrt ((1 + 4 * thetaSeq (k + 1) ^ 2) / (4 * thetaSeq (k + 1) ^ 2)) := by
        rw [Real.sqrt_div (by positivity),
          show 4 * thetaSeq (k + 1) ^ 2 = (2 * thetaSeq (k + 1)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      calc
        (1 + Real.sqrt (1 + 4 * thetaSeq (k + 1) ^ 2)) / 2 / thetaSeq (k + 1)
            = 1 / (2 * thetaSeq (k + 1)) +
              Real.sqrt (1 + 4 * thetaSeq (k + 1) ^ 2) / (2 * thetaSeq (k + 1)) := by ring
        _ = 1 / (2 * thetaSeq (k + 1)) +
            Real.sqrt ((1 + 4 * thetaSeq (k + 1) ^ 2) / (4 * thetaSeq (k + 1) ^ 2)) := by rw [hsq]
        _ = 1 / (2 * thetaSeq (k + 1)) + Real.sqrt (1 / (4 * thetaSeq (k + 1) ^ 2) + 1) := by
            congr 2; field_simp [hkp1_pos.ne']
    rw [h1, h2]
    have hlt : thetaSeq k < thetaSeq (k + 1) := thetaSeq_strictMono (Nat.lt_succ_self k)
    have ha : 1 / (2 * thetaSeq (k + 1)) < 1 / (2 * thetaSeq k) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hb : Real.sqrt (1 / (4 * thetaSeq (k + 1) ^ 2) + 1) <
        Real.sqrt (1 / (4 * thetaSeq k ^ 2) + 1) := by
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hsq : 4 * thetaSeq k ^ 2 < 4 * thetaSeq (k + 1) ^ 2 := by nlinarith
      linarith [one_div_lt_one_div_of_lt (by positivity) hsq]
    linarith
  have hr1 : 0 < thetaSeq (k + 2) / thetaSeq (k + 1) :=
    div_pos (thetaSeq_pos _) hkp1_pos
  have heq1 : thetaSeq k / thetaSeq (k + 1) = (thetaSeq (k + 1) / thetaSeq k)⁻¹ := by
    field_simp [hk_pos.ne', hkp1_pos.ne']
  have heq2 : thetaSeq (k + 1) / thetaSeq (k + 2) = (thetaSeq (k + 2) / thetaSeq (k + 1))⁻¹ := by
    field_simp [hkp1_pos.ne', (thetaSeq_pos (k + 2)).ne']
  rw [heq1, heq2]
  exact inv_strictAnti₀ hr1 hinv_lt

/-- For `k ≥ 2`, `alphaSeq (k + 1) / alphaSeq k` is antitone
(`4_convergence_analysis.tex:446`). -/
theorem alphaSeq_succ_div_antitone :
    Antitone (fun k : ℕ ↦ alphaSeq (k + 3) / alphaSeq (k + 2)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have ht2 : 1 < thetaSeq (k + 4) := one_lt_thetaSeq_of_pos (by omega)
  have hid (m : ℕ) :
      alphaSeq (m + 3) / alphaSeq (m + 2) =
        1 + (1 - thetaSeq (m + 4) / thetaSeq (m + 5)) / (thetaSeq (m + 4) - 1) := by
    rw [alphaSeq_succ (m + 2), alphaSeq_succ (m + 1)]
    have hm1 : thetaSeq (m + 4) ≠ 0 := (thetaSeq_pos _).ne'
    have hm2 : thetaSeq (m + 5) ≠ 0 := (thetaSeq_pos _).ne'
    have hm3 : thetaSeq (m + 4) - 1 ≠ 0 := by
      have := one_lt_thetaSeq_of_pos (show 1 ≤ m + 4 by omega)
      linarith
    field_simp [hm1, hm2, hm3]
    ring
  rw [hid k, hid (k + 1)]
  have hnum_le : 1 - thetaSeq (k + 5) / thetaSeq (k + 6) ≤
      1 - thetaSeq (k + 4) / thetaSeq (k + 5) := by
    linarith [thetaSeq_ratio_strictMono (show k + 4 < k + 5 by omega)]
  have hnum_pos : 0 ≤ 1 - thetaSeq (k + 5) / thetaSeq (k + 6) := by
    have hlt := thetaSeq_strictMono (show k + 5 < k + 6 by omega)
    have hdiv : thetaSeq (k + 5) / thetaSeq (k + 6) ≤ 1 :=
      (div_le_one (thetaSeq_pos _)).mpr hlt.le
    linarith
  have hden_le : thetaSeq (k + 4) - 1 ≤ thetaSeq (k + 5) - 1 := by
    linarith [thetaSeq_strictMono (show k + 4 < k + 5 by omega)]
  have hden_pos : 0 < thetaSeq (k + 4) - 1 := by linarith
  have hdiv :
      (1 - thetaSeq (k + 5) / thetaSeq (k + 6)) / (thetaSeq (k + 5) - 1) ≤
        (1 - thetaSeq (k + 4) / thetaSeq (k + 5)) / (thetaSeq (k + 4) - 1) :=
    div_le_div₀ (hnum_pos.trans hnum_le) hnum_le hden_pos hden_le
  linarith

/-- For any `c ≥ 0` and `k ≥ 2`, `α_k² α_{k+1} / (α_{k+1} + α_k² * (1 + c))` is monotone in `k`
(`4_convergence_analysis.tex:441-467` for `c = 0`, and `appendix_sec4:333` for `c = ε > 0`). -/
theorem adaNAG_step_coeff_mono {c : ℝ} (hc : 0 ≤ c) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    alphaSeq m ^ 2 * alphaSeq (m + 1) / (alphaSeq (m + 1) + alphaSeq m ^ 2 * (1 + c)) ≤
      alphaSeq n ^ 2 * alphaSeq (n + 1) / (alphaSeq (n + 1) + alphaSeq n ^ 2 * (1 + c)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (hm.trans hmn)
  have hm' : m' ≤ n' := by omega
  have hrew (j : ℕ) :
      alphaSeq (j + 2) ^ 2 * alphaSeq (j + 3) /
          (alphaSeq (j + 3) + alphaSeq (j + 2) ^ 2 * (1 + c)) =
        alphaSeq (j + 3) / (alphaSeq (j + 3) / alphaSeq (j + 2) ^ 2 + (1 + c)) := by
    have hpos : alphaSeq (j + 2) ≠ 0 := (alphaSeq_pos (j + 2)).ne'
    have hden1 : alphaSeq (j + 3) + alphaSeq (j + 2) ^ 2 * (1 + c) ≠ 0 := by
      have ha3 : 0 < alphaSeq (j + 3) := alphaSeq_pos (j + 3)
      have ha2 : 0 < alphaSeq (j + 2) := alphaSeq_pos (j + 2)
      positivity
    field_simp [hpos, hden1]
  rw [hrew m', hrew n']
  have hnum : alphaSeq (m' + 3) ≤ alphaSeq (n' + 3) :=
    alphaSeq_mono_of_pos (by omega) (by omega)
  have hnum_pos : 0 ≤ alphaSeq (n' + 3) := (alphaSeq_pos _).le
  have hrat1 : alphaSeq (n' + 3) / alphaSeq (n' + 2) ≤ alphaSeq (m' + 3) / alphaSeq (m' + 2) :=
    alphaSeq_succ_div_antitone hm'
  have hrat2 : 1 / alphaSeq (n' + 2) ≤ 1 / alphaSeq (m' + 2) :=
    one_div_le_one_div_of_le (alphaSeq_pos _) (alphaSeq_mono_of_pos (by omega) (by omega))
  have hden : alphaSeq (n' + 3) / alphaSeq (n' + 2) ^ 2 + (1 + c) ≤
      alphaSeq (m' + 3) / alphaSeq (m' + 2) ^ 2 + (1 + c) := by
    have hprod :
        (alphaSeq (n' + 3) / alphaSeq (n' + 2)) * (1 / alphaSeq (n' + 2)) ≤
          (alphaSeq (m' + 3) / alphaSeq (m' + 2)) * (1 / alphaSeq (m' + 2)) :=
      mul_le_mul hrat1 hrat2 (one_div_nonneg.mpr (alphaSeq_pos _).le)
        (div_nonneg (alphaSeq_pos _).le (alphaSeq_pos _).le)
    have hid_n : alphaSeq (n' + 3) / alphaSeq (n' + 2) ^ 2 =
        (alphaSeq (n' + 3) / alphaSeq (n' + 2)) * (1 / alphaSeq (n' + 2)) := by ring
    have hid_m : alphaSeq (m' + 3) / alphaSeq (m' + 2) ^ 2 =
        (alphaSeq (m' + 3) / alphaSeq (m' + 2)) * (1 / alphaSeq (m' + 2)) := by ring
    linarith
  have hden_pos : 0 < alphaSeq (n' + 3) / alphaSeq (n' + 2) ^ 2 + (1 + c) := by
    have : 0 < alphaSeq (n' + 3) / alphaSeq (n' + 2) ^ 2 :=
      div_pos (alphaSeq_pos _) (sq_pos_of_pos (alphaSeq_pos _))
    linarith
  exact div_le_div₀ hnum_pos hnum hden_pos hden

/-- Threshold `\bar{\epsilon}_N` from `eq:epsilon_bar`
(`appendix_sec4_adanag_additional.tex:136`). -/
def barEpsilon (N : ℕ) : ℝ :=
  (1 / alphaSeq 2 ^ 2 + 1 / alphaSeq 3 - 1 / alphaSeq N ^ 2) * alphaSeq (N + 1) - 1

/-- Definitional unfolding of `barEpsilon`. -/
theorem barEpsilon_def (N : ℕ) :
    barEpsilon N = (1 / alphaSeq 2 ^ 2 + 1 / alphaSeq 3 - 1 / alphaSeq N ^ 2) *
      alphaSeq (N + 1) - 1 := by rfl

/-- Exact characterization of `barEpsilon N` via `adaNAGConst`:
`α_N² α_{N+1} / (α_{N+1} + α_N² (1 + barEpsilon N)) = adaNAGConst`. -/
theorem relaxed_coeff_at_barEpsilon (N : ℕ) :
    alphaSeq N ^ 2 * alphaSeq (N + 1) /
        (alphaSeq (N + 1) + alphaSeq N ^ 2 * (1 + barEpsilon N)) =
      adaNAGConst := by
  rw [barEpsilon_def, adaNAGConst_def]
  have ha2 : alphaSeq 2 ≠ 0 := (alphaSeq_pos 2).ne'
  have ha3 : alphaSeq 3 ≠ 0 := (alphaSeq_pos 3).ne'
  have haN : alphaSeq N ≠ 0 := (alphaSeq_pos N).ne'
  have haNp1 : alphaSeq (N + 1) ≠ 0 := (alphaSeq_pos (N + 1)).ne'
  have hden : alphaSeq (N + 1) +
      alphaSeq N ^ 2 * (1 + ((1 / alphaSeq 2 ^ 2 + 1 / alphaSeq 3 - 1 / alphaSeq N ^ 2) *
        alphaSeq (N + 1) - 1)) =
      alphaSeq N ^ 2 * alphaSeq (N + 1) * (1 / alphaSeq 2 ^ 2 + 1 / alphaSeq 3) := by
    field_simp [haN]
    ring
  rw [hden]
  have hsum : alphaSeq 3 + alphaSeq 2 ^ 2 ≠ 0 := by
    have := alphaSeq_pos 3
    positivity
  field_simp [ha2, ha3, haN, haNp1, hsum]

/-- For every `N ≥ 3`, `0 < barEpsilon N`. -/
theorem barEpsilon_pos {N : ℕ} (hN : 3 ≤ N) : 0 < barEpsilon N := by
  have ha3 : 0 < alphaSeq 3 := alphaSeq_pos 3
  have ha2 : 0 < alphaSeq 2 := alphaSeq_pos 2
  have haN_sq : 1 / alphaSeq N ^ 2 ≤ 1 / alphaSeq 3 ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos ha3)
      (by have := alphaSeq_mono_of_pos (by omega) hN; nlinarith)
  have hlt : alphaSeq 3 < alphaSeq (N + 1) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, alphaSeq_succ, alphaSeq_succ]
    exact alphaPos_strictMono (by omega)
  have hlt23 : alphaSeq 2 < alphaSeq 3 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, show (3 : ℕ) = 2 + 1 by rfl, alphaSeq_succ, alphaSeq_succ]
    exact alphaPos_strictMono (by omega)
  have h23sq : 1 / alphaSeq 3 ^ 2 < 1 / alphaSeq 2 ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos ha2) (by nlinarith)
  have hcoeff : 1 / alphaSeq 3 < 1 / alphaSeq 2 ^ 2 + 1 / alphaSeq 3 - 1 / alphaSeq N ^ 2 := by
    linarith [haN_sq, h23sq]
  have hmul : (1 / alphaSeq 3) * alphaSeq 3 <
      (1 / alphaSeq 2 ^ 2 + 1 / alphaSeq 3 - 1 / alphaSeq N ^ 2) * alphaSeq (N + 1) :=
    mul_lt_mul' hcoeff.le hlt ha3.le (lt_trans (one_div_pos.mpr ha3) hcoeff)
  have h31 : (1 / alphaSeq 3) * alphaSeq 3 = 1 := one_div_mul_cancel ha3.ne'
  rw [barEpsilon_def]
  linarith

/-- Numerical bound `(1e-6 : ℝ) < barEpsilon 3` (actually `0.3 < barEpsilon 3`, used in
`thm:adanag_local_smooth`). -/
theorem barEpsilon_three_gt : (0.3 : ℝ) < barEpsilon 3 := by
  obtain ⟨_, ha2u⟩ := alphaSeq_two_bounds
  obtain ⟨ha3l, ha3u⟩ := alphaSeq_three_bounds
  have ha4l : 0.36954029 < alphaSeq 4 :=
    lt_trans ha3l (by rw [show (3 : ℕ) = 2 + 1 by rfl, show (4 : ℕ) = 3 + 1 by rfl,
      alphaSeq_succ, alphaSeq_succ]; exact alphaPos_strictMono (by omega))
  rw [barEpsilon_def]
  have h2sq : alphaSeq 2 ^ 2 < (0.34824941 : ℝ) ^ 2 := by nlinarith
  have h2inv : 1 / (0.34824941 : ℝ) ^ 2 < 1 / alphaSeq 2 ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) h2sq
  have h3inv : 1 / (0.36954033 : ℝ) < 1 / alphaSeq 3 := one_div_lt_one_div_of_lt (by linarith) ha3u
  have h3sq : (0.36954029 : ℝ) ^ 2 < alphaSeq 3 ^ 2 := by nlinarith
  have h3sqinv : 1 / alphaSeq 3 ^ 2 < 1 / (0.36954029 : ℝ) ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) h3sq
  have hfactor : (3.62 : ℝ) < 1 / alphaSeq 2 ^ 2 + 1 / alphaSeq 3 - 1 / alphaSeq 3 ^ 2 := by
    have hc : (3.62 : ℝ) <
        1 / (0.34824941 : ℝ) ^ 2 + 1 / 0.36954033 - 1 / (0.36954029 : ℝ) ^ 2 := by
      norm_num
    have hd : 1 / (0.34824941 : ℝ) ^ 2 + 1 / 0.36954033 - 1 / (0.36954029 : ℝ) ^ 2 <
        1 / alphaSeq 2 ^ 2 + 1 / alphaSeq 3 - 1 / alphaSeq 3 ^ 2 :=
      sub_lt_sub (add_lt_add h2inv h3inv) h3sqinv
    exact hc.trans hd
  have hmul : (3.62 : ℝ) * 0.36954029 <
      (1 / alphaSeq 2 ^ 2 + 1 / alphaSeq 3 - 1 / alphaSeq 3 ^ 2) * alphaSeq 4 := by
    gcongr
  have hc : (0.3 : ℝ) < (3.62 : ℝ) * 0.36954029 - 1 := by norm_num
  linarith [hc, hmul]

/-- For `N ≥ 3`, `0 ≤ ε ≤ barEpsilon N`, and `k ≥ N`,
`adaNAGConst ≤ α_k² α_{k+1} / (α_{k+1} + α_k² (1 + ε))`. -/
theorem adaNAGConst_le_relaxed_coeff {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεb : ε ≤ barEpsilon N) {k : ℕ} (hk : N ≤ k) :
    adaNAGConst ≤ alphaSeq k ^ 2 * alphaSeq (k + 1) /
      (alphaSeq (k + 1) + alphaSeq k ^ 2 * (1 + ε)) := by
  have h1 : adaNAGConst ≤ alphaSeq N ^ 2 * alphaSeq (N + 1) /
      (alphaSeq (N + 1) + alphaSeq N ^ 2 * (1 + ε)) := by
    rw [← relaxed_coeff_at_barEpsilon N]
    have hnum_nn : 0 ≤ alphaSeq N ^ 2 * alphaSeq (N + 1) :=
      mul_nonneg (sq_nonneg _) (alphaSeq_pos _).le
    have hden_pos : 0 < alphaSeq (N + 1) + alphaSeq N ^ 2 * (1 + ε) := by
      have := alphaSeq_pos (N + 1)
      positivity
    have hden_le : alphaSeq (N + 1) + alphaSeq N ^ 2 * (1 + ε) ≤
        alphaSeq (N + 1) + alphaSeq N ^ 2 * (1 + barEpsilon N) := by
      gcongr
    exact div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
  exact h1.trans (adaNAG_step_coeff_mono hε0 (by omega) hk)

/-- Polynomial lower bound on the partial sum of `thetaSeq (i + 2) ^ 2`:
`k * (k^2 + 12*k + 47) / 12 ≤ ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2` (`thm:main_tight`). -/
theorem poly_le_sum_Icc_thetaSeq_sq (k : ℕ) :
    ((k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47)) / 12 ≤
      ∑ i ∈ Finset.Icc 1 k, thetaSeq (i + 2) ^ 2 := by
  have hbase : ((k : ℝ) * ((k : ℝ) ^ 2 + 12 * (k : ℝ) + 47)) / 12 ≤
      ∑ i ∈ Finset.Icc 1 k, (((i : ℝ) + 4) / 2) ^ 2 := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hpoly :
          (((m : ℝ) + 1) * (((m : ℝ) + 1) ^ 2 + 12 * ((m : ℝ) + 1) + 47)) / 12 -
            ((m : ℝ) * ((m : ℝ) ^ 2 + 12 * (m : ℝ) + 47)) / 12 ≤
            ((((m + 1 : ℕ) : ℝ) + 4) / 2) ^ 2 := by
        push_cast
        nlinarith
      push_cast
      linarith
  have hterm (i : ℕ) : (((i : ℝ) + 4) / 2) ^ 2 ≤ thetaSeq (i + 2) ^ 2 := by
    have h1 : (((i : ℝ) + 2 + 2) / 2) ≤ thetaSeq (i + 2) := by
      simpa [Nat.cast_add] using half_add_two_le_thetaSeq (i + 2)
    have h1' : (((i : ℝ) + 4) / 2) ≤ thetaSeq (i + 2) := by linarith
    have h0 : (0 : ℝ) ≤ ((i : ℝ) + 4) / 2 := by positivity
    exact pow_le_pow_left₀ h0 h1' 2
  exact hbase.trans (Finset.sum_le_sum fun i _ ↦ hterm i)

end Papers.arxiv_2505_11670
