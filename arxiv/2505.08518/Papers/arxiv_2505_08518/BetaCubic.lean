module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhao Zhang, Zhihan Zhu, Yong Xia,
   "SPP-SBL: Space-Power Prior Sparse Bayesian Learning for Block Sparse Recovery",
   arXiv:2505.08518 (v2), https://arxiv.org/abs/2505.08518, DOI:
   https://doi.org/10.1109/TSP.2026.3671631. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08518.Defs
public import PaperLib.Analysis.Polynomial.CubicRoots.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coupling-Parameter Cubic Stationarity Analysis (Theorems 1 and 2)

Exact partial derivative of the EM surrogate `qAlphaBeta` with respect to each coupling weight
`β_i`, clearing of denominators to the equivalent cubic polynomial `betaCubic`, Theorem 1
(uniqueness of the positive real root and global optimality on `(0, ∞)`), three-real-root
characterization identifying `Cubic.realRoot3` as the unique positive root, depressed cubic and
Cardano complex root formulas, and Theorem 2 (strict upper bound `0 < β_i < c / d`).

## Main declarations
* `Papers.arxiv_2505_08518.hasDerivAt_qAlphaBeta_beta`: exact derivative of `qAlphaBeta` along
  coordinate `β_i` matching `betaStationaryFun`.
* `Papers.arxiv_2505_08518.eval_betaCubic_eq`,
  `Papers.arxiv_2505_08518.betaStationaryFun_eq_zero_iff_eval_betaCubic_eq_zero`: clearing of
  denominators between the rational stationarity equation and `betaCubic`.
* `Papers.arxiv_2505_08518.strictAntiOn_betaStationaryFun`,
  `Papers.arxiv_2505_08518.vieta_prod_roots_betaCubic`,
  `Papers.arxiv_2505_08518.existsUnique_pos_root_betaStationaryFun`,
  `Papers.arxiv_2505_08518.existsUnique_pos_root_betaCubic`,
  `Papers.arxiv_2505_08518.existsUnique_pos_root_beta_update`: Theorem 1 and unique global
  maximality on `(0, ∞)`.
* `Papers.arxiv_2505_08518.betaCubic_three_distinct_real_roots`,
  `Papers.arxiv_2505_08518.betaCubic_realRoot1_lt_realRoot2_lt_zero`,
  `Papers.arxiv_2505_08518.betaCubic_realRoot3_pos`,
  `Papers.arxiv_2505_08518.betaCubic_realRoot3_is_unique_pos_root`,
  `Papers.arxiv_2505_08518.betaCubic_discr_pos`: three-real-root structure and `realRoot3`.
* `Papers.arxiv_2505_08518.depressedP`, `Papers.arxiv_2505_08518.depressedQ`,
  `Papers.arxiv_2505_08518.cardanoDelta`, `Papers.arxiv_2505_08518.omegaC`,
  `Papers.arxiv_2505_08518.depressed_cubic_shift`,
  `Papers.arxiv_2505_08518.cardano_complex_roots`,
  `Papers.arxiv_2505_08518.exists_cardano_compatible_cubeRoots`,
  `Papers.arxiv_2505_08518.cardanoDelta_eq_neg_discr_div`,
  `Papers.arxiv_2505_08518.betaCubic_cardanoDelta_neg`,
  `Papers.arxiv_2505_08518.betaCubic_cardano_roots_eq_realRoots`,
  `Papers.arxiv_2505_08518.exists_cardano_unique_pos_real_root_betaCubic`,
  `Papers.arxiv_2505_08518.cardanoSqrtDelta`, `Papers.arxiv_2505_08518.cardanoCbrt`,
  `Papers.arxiv_2505_08518.cardanoU`, `Papers.arxiv_2505_08518.cardanoV`,
  `Papers.arxiv_2505_08518.cardanoRoot₁`, `Papers.arxiv_2505_08518.cardanoRoot₂`,
  `Papers.arxiv_2505_08518.cardanoRoot₃`,
  `Papers.arxiv_2505_08518.cardanoUV_eq_of_cardanoDelta_neg`,
  `Papers.arxiv_2505_08518.cardanoRoot_eq_realRoots_of_cardanoDelta_neg`,
  `Papers.arxiv_2505_08518.betaCubic_cardanoRoot_eq_realRoots`,
  `Papers.arxiv_2505_08518.betaCubic_principal_cardano_roots_eq_realRoots`: depressed cubic,
  Cardano complex roots over `ℂ`, principal-branch cube roots, and exact identification of
  `cardanoRoot₁` with `realRoot3`.
* `Papers.arxiv_2505_08518.eval_betaCubic_at_c_div_d`,
  `Papers.arxiv_2505_08518.eval_betaCubic_at_c_div_d_pos`,
  `Papers.arxiv_2505_08518.betaCubic_unique_pos_root_lt_c_div_d`,
  `Papers.arxiv_2505_08518.beta_update_mem_Ioo_zero_c_div_d`: Theorem 2 upper bound `c / d`.

## Source correspondence
* `SPP_SBL.tex` (`arXiv:2505.08518v2`):
  eq. `\eqref{cubic}` (L592–593), Theorem 1 (`\label{Thm1}`, L598–622), eqs.
  `\eqref{original cubic}`–`\eqref{simplify}` (L605–610), Vieta product (L613), depressed cubic
  and Cardano equations `\eqref{kadan}`–`\eqref{posterior_beta}` (L631–656), and Theorem 2
  (`\label{Thm2}`, L658–672).
-/

public section

namespace Papers.arxiv_2505_08518

open Polynomial

/-! ### Part 1: Exact Partial Derivative of `qAlphaBeta` with respect to `β_i` -/

private lemma leftCoupling_update_of_ne {n : ℕ} (β : Fin (n - 1) → ℝ) (i : Fin (n - 1))
    (k : Fin n) (hk : k.val ≠ i.val + 1) (x : ℝ) :
    leftCoupling (Function.update β i x) k = leftCoupling β k := by
  classical
  rw [leftCoupling_def, leftCoupling_def]
  split_ifs with h
  · have hne : (⟨k.val - 1, by omega⟩ : Fin (n - 1)) ≠ i := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp at hv; omega
    exact Function.update_of_ne hne x β
  · rfl

private lemma rightCoupling_update_of_ne {n : ℕ} (β : Fin (n - 1) → ℝ) (i : Fin (n - 1))
    (k : Fin n) (hk : k.val ≠ i.val) (x : ℝ) :
    rightCoupling (Function.update β i x) k = rightCoupling β k := by
  classical
  rw [rightCoupling_def, rightCoupling_def]
  split_ifs with h
  · have hne : (⟨k.val, by omega⟩ : Fin (n - 1)) ≠ i := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp at hv; omega
    exact Function.update_of_ne hne x β
  · rfl

private lemma sppPrecision_update_eq_i0 {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) (x : ℝ) :
    sppPrecision α (Function.update β i x) ⟨i.val, by omega⟩ =
      betaA α β i + x * α ⟨i.val + 1, by omega⟩ := by
  classical
  have hi0 : i.val + 1 < n := by omega
  rw [sppPrecision_def, betaA_def, rightCoupling_of_lt _ _ hi0, rightNeighbor_of_lt _ _ hi0,
    leftCoupling_update_of_ne β i ⟨i.val, by omega⟩ (by dsimp; omega)]
  have heq : (⟨i.val, by omega⟩ : Fin (n - 1)) = i := Fin.ext rfl
  rw [heq, Function.update_self]

private lemma sppPrecision_update_eq_i1 {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) (x : ℝ) :
    sppPrecision α (Function.update β i x) ⟨i.val + 1, by omega⟩ =
      betaE α β i + x * α ⟨i.val, by omega⟩ := by
  classical
  have hpos : 0 < (⟨i.val + 1, by omega⟩ : Fin n).val := by dsimp; omega
  rw [sppPrecision_def, betaE_def, leftCoupling_of_pos _ _ hpos, leftNeighbor_of_pos _ _ hpos,
    rightCoupling_update_of_ne β i ⟨i.val + 1, by omega⟩ (by dsimp; omega)]
  have heq : (⟨i.val + 1 - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by simp)
  have hln : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := Fin.ext (by simp)
  rw [heq, Function.update_self, hln]
  ring

private lemma sppPrecision_update_of_ne {n : ℕ} (α : Fin n → ℝ) (β : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) (k : Fin n) (hk0 : k ≠ ⟨i.val, by omega⟩)
    (hk1 : k ≠ ⟨i.val + 1, by omega⟩) (x : ℝ) :
    sppPrecision α (Function.update β i x) k = sppPrecision α β k := by
  rw [sppPrecision_def, sppPrecision_def,
    leftCoupling_update_of_ne β i k (fun h ↦ hk1 (Fin.ext h)),
    rightCoupling_update_of_ne β i k (fun h ↦ hk0 (Fin.ext h))]

private lemma hasDerivAt_log_affine_term (K A α s t : ℝ) (hpos : 0 < A + t * α) :
    HasDerivAt
      (fun x ↦ K - (1 / 2 : ℝ) * (A + x * α) * s + (1 / 2 : ℝ) * Real.log (A + x * α))
      (-(1 / 2 : ℝ) * α * s + (1 / 2 : ℝ) * (α / (A + t * α))) t := by
  have haff : HasDerivAt (fun x ↦ A + x * α) α t := by
    simpa [one_mul] using ((hasDerivAt_id t).mul_const α).const_add A
  have hlin : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * (A + x * α) * s) ((1 / 2 : ℝ) * α * s) t := by
    simpa [mul_assoc] using (haff.const_mul (1 / 2 : ℝ)).mul_const s
  have hlog := (haff.log hpos.ne').const_mul (1 / 2 : ℝ)
  convert ((hasDerivAt_const t K).sub hlin).add hlog using 1; ring

/-- Exact partial derivative of the EM surrogate `qAlphaBeta` with respect to coupling weight
`β_i` at `t > 0`, matching the first-order stationarity equation. -/
theorem hasDerivAt_qAlphaBeta_beta {n : ℕ} (a b c d : ℝ) (s α : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) (i : Fin (n - 1))
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ qAlphaBeta a b c d s α (Function.update β i x))
      (betaStationaryFun c d (betaA α β i) (betaE α β i) (betaB α s i)
        (α ⟨i.val, by omega⟩) (α ⟨i.val + 1, by omega⟩) t) t := by
  classical
  let i0 : Fin n := ⟨i.val, by omega⟩
  let i1 : Fin n := ⟨i.val + 1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have hA : 0 < betaA α β i := betaA_pos hα hβ i
  have hE : 0 < betaE α β i := betaE_pos hα hβ i
  have hα0 : 0 < α i0 := hα i0
  have hα1 : 0 < α i1 := hα i1
  let d0 : ℝ := -(1 / 2 : ℝ) * α i1 * s i0 + (1 / 2 : ℝ) * (α i1 / (betaA α β i + t * α i1))
  let d1 : ℝ := -(1 / 2 : ℝ) * α i0 * s i1 + (1 / 2 : ℝ) * (α i0 / (betaE α β i + t * α i0))
  have hterm : ∀ k : Fin n,
      HasDerivAt
        (fun x ↦ (a - 1) * Real.log (α k) - b * α k -
          (1 / 2 : ℝ) * sppPrecision α (Function.update β i x) k * s k +
          (1 / 2 : ℝ) * Real.log (sppPrecision α (Function.update β i x) k))
        (if k = i0 then d0 else if k = i1 then d1 else 0) t := by
    intro k
    by_cases hk0 : k = i0
    · subst hk0; simp only [↓reduceIte]
      have heq : (fun x ↦ (a - 1) * Real.log (α i0) - b * α i0 -
          (1 / 2 : ℝ) * sppPrecision α (Function.update β i x) i0 * s i0 +
          (1 / 2 : ℝ) * Real.log (sppPrecision α (Function.update β i x) i0)) =
        (fun x ↦ ((a - 1) * Real.log (α i0) - b * α i0) -
          (1 / 2 : ℝ) * (betaA α β i + x * α i1) * s i0 +
          (1 / 2 : ℝ) * Real.log (betaA α β i + x * α i1)) := by
        ext x; rw [sppPrecision_update_eq_i0]
      rw [heq]; exact hasDerivAt_log_affine_term _ _ _ _ _ (by positivity)
    · by_cases hk1 : k = i1
      · subst hk1; simp only [hk0, ↓reduceIte]
        have heq : (fun x ↦ (a - 1) * Real.log (α i1) - b * α i1 -
            (1 / 2 : ℝ) * sppPrecision α (Function.update β i x) i1 * s i1 +
            (1 / 2 : ℝ) * Real.log (sppPrecision α (Function.update β i x) i1)) =
          (fun x ↦ ((a - 1) * Real.log (α i1) - b * α i1) -
            (1 / 2 : ℝ) * (betaE α β i + x * α i0) * s i1 +
            (1 / 2 : ℝ) * Real.log (betaE α β i + x * α i0)) := by
          ext x; rw [sppPrecision_update_eq_i1]
        rw [heq]; exact hasDerivAt_log_affine_term _ _ _ _ _ (by positivity)
      · simp only [hk0, hk1, ↓reduceIte]
        have heq : (fun x ↦ (a - 1) * Real.log (α k) - b * α k -
            (1 / 2 : ℝ) * sppPrecision α (Function.update β i x) k * s k +
            (1 / 2 : ℝ) * Real.log (sppPrecision α (Function.update β i x) k)) =
          (fun _ ↦ (a - 1) * Real.log (α k) - b * α k -
            (1 / 2 : ℝ) * sppPrecision α β k * s k +
            (1 / 2 : ℝ) * Real.log (sppPrecision α β k)) := by
          ext x; rw [sppPrecision_update_of_ne α β i k hk0 hk1 x]
        rw [heq]; exact hasDerivAt_const t _
  have hsum1_val :
      (∑ k : Fin n, if k = i0 then d0 else if k = i1 then d1 else 0) = d0 + d1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte]; congr 1
    have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single i1]
    · simp [hi01.symm]
    · intro k hk hki1; simp [(Finset.mem_erase.mp hk).1, hki1]
    · intro h; exact absurd hi1_mem h
  have hsum1 := hsum1_val ▸ HasDerivAt.fun_sum fun k _ ↦ hterm k
  have hterm2 : ∀ j : Fin (n - 1),
      HasDerivAt
        (fun x ↦ (c - 1) * Real.log (Function.update β i x j) - d * Function.update β i x j)
        (if j = i then (c - 1) / t - d else 0) t := by
    intro j
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]
      have heq : (fun x ↦ (c - 1) * Real.log (Function.update β j x j) -
          d * Function.update β j x j) =
        (fun x ↦ (c - 1) * Real.log x - d * x) := by ext x; rw [Function.update_self]
      rw [heq]
      have hlog := (Real.hasDerivAt_log ht.ne').const_mul (c - 1)
      have hlin : HasDerivAt (fun x ↦ d * x) d t := by simpa using (hasDerivAt_id t).const_mul d
      convert hlog.sub hlin using 1; rw [div_eq_mul_inv]
    · simp only [hj, ↓reduceIte]
      have heq : (fun x ↦ (c - 1) * Real.log (Function.update β i x j) -
          d * Function.update β i x j) =
        (fun _ ↦ (c - 1) * Real.log (β j) - d * β j) := by ext x; rw [Function.update_of_ne hj]
      rw [heq]; exact hasDerivAt_const t _
  have hsum2 : HasDerivAt
      (fun x ↦ ∑ j : Fin (n - 1),
        ((c - 1) * Real.log (Function.update β i x j) - d * Function.update β i x j))
      ((c - 1) / t - d) t := by
    convert HasDerivAt.fun_sum fun j _ ↦ hterm2 j using 1; simp
  have hq : (fun x ↦ qAlphaBeta a b c d s α (Function.update β i x)) =
      (fun x ↦ (∑ k : Fin n, ((a - 1) * Real.log (α k) - b * α k -
          (1 / 2 : ℝ) * sppPrecision α (Function.update β i x) k * s k +
          (1 / 2 : ℝ) * Real.log (sppPrecision α (Function.update β i x) k))) +
        ∑ j : Fin (n - 1),
          ((c - 1) * Real.log (Function.update β i x j) - d * Function.update β i x j)) := by
    ext x; rw [qAlphaBeta_def]
  rw [hq]
  convert hsum1.add hsum2 using 1
  dsimp only [d0, d1]; rw [betaStationaryFun_def, betaB_def]; ring

/-! ### Part 2: Clearing Denominators -/

/-- Exact clearing-of-denominators identity between `betaCubic` and `betaStationaryFun`. -/
theorem eval_betaCubic_eq (c d A E B α₀ α₁ t : ℝ)
    (ht : t ≠ 0) (hAt : A + t * α₁ ≠ 0) (hEt : E + t * α₀ ≠ 0) :
    (betaCubic c d A E B α₀ α₁).toPoly.eval t =
      -2 * t * (A + t * α₁) * (E + t * α₀) * betaStationaryFun c d A E B α₀ α₁ t := by
  rw [Cubic.eval_toPoly, betaCubic_a, betaCubic_b, betaCubic_c, betaCubic_d,
    betaStationaryFun_def]
  have h1 : t * ((c - 1) / t) = c - 1 := mul_div_cancel₀ _ ht
  have h2 : (A + t * α₁) * (α₁ / (A + t * α₁)) = α₁ := mul_div_cancel₀ _ hAt
  have h3 : (E + t * α₀) * (α₀ / (E + t * α₀)) = α₀ := mul_div_cancel₀ _ hEt
  linear_combination
    2 * (A + t * α₁) * (E + t * α₀) * h1 + t * (E + t * α₀) * h2 + t * (A + t * α₁) * h3

/-- Equivalence of zeros on `(0, ∞)` between `betaStationaryFun` and `betaCubic`. -/
theorem betaStationaryFun_eq_zero_iff_eval_betaCubic_eq_zero {c d A E B α₀ α₁ t : ℝ}
    (ht : 0 < t) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    betaStationaryFun c d A E B α₀ α₁ t = 0 ↔
      (betaCubic c d A E B α₀ α₁).toPoly.eval t = 0 := by
  have hAt : 0 < A + t * α₁ := by positivity
  have hEt : 0 < E + t * α₀ := by positivity
  rw [eval_betaCubic_eq c d A E B α₀ α₁ t ht.ne' hAt.ne' hEt.ne', mul_eq_zero]
  have hfac : -2 * t * (A + t * α₁) * (E + t * α₀) ≠ 0 := by
    have : 0 < 2 * t * (A + t * α₁) * (E + t * α₀) := by positivity
    linarith
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hfac⟩

/-- Sign equivalence on `(0, ∞)`: `betaStationaryFun > 0` iff `betaCubic < 0`. -/
theorem betaStationaryFun_pos_iff_eval_betaCubic_neg {c d A E B α₀ α₁ t : ℝ}
    (ht : 0 < t) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    0 < betaStationaryFun c d A E B α₀ α₁ t ↔
      (betaCubic c d A E B α₀ α₁).toPoly.eval t < 0 := by
  have hAt : 0 < A + t * α₁ := by positivity
  have hEt : 0 < E + t * α₀ := by positivity
  rw [eval_betaCubic_eq c d A E B α₀ α₁ t ht.ne' hAt.ne' hEt.ne']
  have : 0 < 2 * t * (A + t * α₁) * (E + t * α₀) := by positivity
  constructor <;> intro h <;> nlinarith

/-- Sign equivalence on `(0, ∞)`: `betaStationaryFun < 0` iff `betaCubic > 0`. -/
theorem betaStationaryFun_neg_iff_eval_betaCubic_pos {c d A E B α₀ α₁ t : ℝ}
    (ht : 0 < t) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    betaStationaryFun c d A E B α₀ α₁ t < 0 ↔
      0 < (betaCubic c d A E B α₀ α₁).toPoly.eval t := by
  have hAt : 0 < A + t * α₁ := by positivity
  have hEt : 0 < E + t * α₀ := by positivity
  rw [eval_betaCubic_eq c d A E B α₀ α₁ t ht.ne' hAt.ne' hEt.ne']
  have : 0 < 2 * t * (A + t * α₁) * (E + t * α₀) := by positivity
  constructor <;> intro h <;> nlinarith

/-! ### Part 3: Uniqueness of the Positive Root and Global Optimality -/

/-- Strict monotonicity of `betaStationaryFun` on `(0, ∞)` when `c > 1`. -/
theorem strictAntiOn_betaStationaryFun {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    StrictAntiOn (betaStationaryFun c d A E B α₀ α₁) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  rw [betaStationaryFun_def, betaStationaryFun_def]
  have h1 := div_lt_div_of_pos_left (show 0 < c - 1 by linarith) hx hxy
  have h2 := div_lt_div_of_pos_left hα₁ (show 0 < A + x * α₁ by positivity)
    (show A + x * α₁ < A + y * α₁ by nlinarith)
  have h3 := div_lt_div_of_pos_left hα₀ (show 0 < E + x * α₀ by positivity)
    (show E + x * α₀ < E + y * α₀ by nlinarith)
  linarith

/-- Vieta's product formula for the three roots of `betaCubic` over any commutative `ℝ`-algebra
`R` (in particular `ℝ` or `ℂ`). -/
theorem vieta_prod_roots_betaCubic {R : Type*} [CommRing R] [Algebra ℝ R]
    {c d A E B α₀ α₁ : ℝ} {r₁ r₂ r₃ : R}
    (hsplit : (betaCubic c d A E B α₀ α₁).toPoly.map (algebraMap ℝ R) =
      C (algebraMap ℝ R (betaCubic c d A E B α₀ α₁).a) *
        (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    algebraMap ℝ R (2 * (B + d) * α₀ * α₁) * (r₁ * r₂ * r₃) =
      algebraMap ℝ R (-2 * (1 - c) * A * E) := by
  have hev := congrArg (fun p : R[X] ↦ p.eval 0) hsplit
  simp only [eval_map, eval₂_at_zero, eval_mul, eval_C, eval_sub, eval_X, zero_sub] at hev
  have h0 : (betaCubic c d A E B α₀ α₁).toPoly.coeff 0 = (betaCubic c d A E B α₀ α₁).d := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Cubic.eval_toPoly]; ring
  rw [h0, betaCubic_a, betaCubic_d] at hev
  have hneg : algebraMap ℝ R (-(2 * (1 - c) * A * E)) =
      algebraMap ℝ R (2 * (B + d) * α₀ * α₁) * (r₁ * r₂ * r₃) := by rw [map_neg, hev]; ring
  rw [← hneg]; congr 1; ring

/-- Real Vieta product identity for `betaCubic` in division form. -/
theorem vieta_prod_roots_betaCubic_real {c d A E B α₀ α₁ r₁ r₂ r₃ : ℝ}
    (hBd : 0 < B + d) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsplit : (betaCubic c d A E B α₀ α₁).toPoly =
      C (betaCubic c d A E B α₀ α₁).a * (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    r₁ * r₂ * r₃ = -((1 - c) * A * E) / ((B + d) * α₀ * α₁) := by
  have hmap : (betaCubic c d A E B α₀ α₁).toPoly.map (algebraMap ℝ ℝ) =
      C (algebraMap ℝ ℝ (betaCubic c d A E B α₀ α₁).a) *
        (X - C r₁) * (X - C r₂) * (X - C r₃) := by simpa using hsplit
  have hprod := vieta_prod_roots_betaCubic hmap
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hprod
  have hden : (B + d) * α₀ * α₁ ≠ 0 := by positivity
  field_simp [hden]; linarith

/-- Positivity of the Vieta root product `-((1 - c) A E) / ((B + d) α₀ α₁)` when `c > 1`. -/
theorem vieta_prod_roots_betaCubic_pos {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    0 < -((1 - c) * A * E) / ((B + d) * α₀ * α₁) := by
  have hc1 : 0 < c - 1 := by linarith
  have h1 : 0 < (c - 1) * A * E := by positivity
  exact div_pos (by linarith) (by positivity)

private lemma exists_pos_eval_betaCubic_pos {c d A E B α₀ α₁ : ℝ}
    (hBd : 0 < B + d) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ M : ℝ, 0 < M ∧ 0 < (betaCubic c d A E B α₀ α₁).toPoly.eval M := by
  set P := betaCubic c d A E B α₀ α₁
  have ha : 0 < P.a := betaCubic_a_pos hBd hα₀ hα₁
  set M : ℝ := max 1 ((|P.b| + |P.c| + |P.d| + 1) / P.a)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hMa : |P.b| + |P.c| + |P.d| + 1 ≤ P.a * M := by
    have := (div_le_iff₀ ha).mp (le_max_right 1 ((|P.b| + |P.c| + |P.d| + 1) / P.a)); linarith
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM0
  have hb_bd : -(|P.b| * M ^ 2) ≤ P.b * M ^ 2 := by have := neg_abs_le P.b; nlinarith
  have hc_bd : -(|P.c| * M ^ 2) ≤ P.c * M := by
    have := neg_abs_le P.c
    have := mul_le_mul_of_nonneg_left (show M ≤ M ^ 2 by nlinarith) (abs_nonneg P.c)
    nlinarith
  have hd_bd : -(|P.d| * M ^ 2) ≤ P.d := by
    have := neg_abs_le P.d
    have := mul_le_mul_of_nonneg_left (show 1 ≤ M ^ 2 by nlinarith) (abs_nonneg P.d)
    nlinarith
  refine ⟨M, hM0, ?_⟩
  rw [Cubic.eval_toPoly]
  have hcub := mul_le_mul_of_nonneg_right hMa hM2_pos.le
  nlinarith

/-- Cubic polynomial form of the unique positive real root existence theorem: for `c > 1`,
`B + d > 0`, and positive `A, E, α₀, α₁`, `betaCubic` has a unique positive real root. -/
theorem existsUnique_pos_root_betaCubic {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃! t : ℝ, 0 < t ∧ (betaCubic c d A E B α₀ α₁).toPoly.eval t = 0 := by
  set P := betaCubic c d A E B α₀ α₁
  obtain ⟨M, hM0, hMP⟩ := exists_pos_eval_betaCubic_pos (c := c) (A := A) (E := E) hBd hα₀ hα₁
  have h0 : P.toPoly.eval 0 < 0 := by
    rw [Cubic.eval_toPoly, show P.a * 0 ^ 3 + P.b * 0 ^ 2 + P.c * 0 + P.d = P.d by ring]
    exact betaCubic_d_neg hc hA hE
  obtain ⟨r, hrIcc, hr0⟩ :=
    intermediate_value_Icc hM0.le P.toPoly.continuous.continuousOn ⟨h0.le, hMP.le⟩
  have hrpos : 0 < r := hrIcc.1.lt_of_ne' fun h ↦ by rw [h] at hr0; linarith
  refine ⟨r, ⟨hrpos, hr0⟩, fun y ⟨hypos, hy0⟩ ↦ ?_⟩
  have hfr := (betaStationaryFun_eq_zero_iff_eval_betaCubic_eq_zero hrpos hA hE hα₀ hα₁).mpr hr0
  have hfy := (betaStationaryFun_eq_zero_iff_eval_betaCubic_eq_zero hypos hA hE hα₀ hα₁).mpr hy0
  exact (strictAntiOn_betaStationaryFun hc hA hE hα₀ hα₁).injOn hypos hrpos (hfy.trans hfr.symm)

/-- Rational stationarity form of the unique positive real root existence theorem: for `c > 1`,
`B + d > 0`, and positive `A, E, α₀, α₁`, `betaStationaryFun` has a unique positive real root. -/
theorem existsUnique_pos_root_betaStationaryFun {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃! t : ℝ, 0 < t ∧ betaStationaryFun c d A E B α₀ α₁ t = 0 := by
  obtain ⟨r, ⟨hrpos, hr0⟩, huniq⟩ := existsUnique_pos_root_betaCubic hc hBd hA hE hα₀ hα₁
  refine ⟨r, ⟨hrpos,
    (betaStationaryFun_eq_zero_iff_eval_betaCubic_eq_zero hrpos hA hE hα₀ hα₁).mpr hr0⟩,
    fun y ⟨hypos, hy0⟩ ↦ huniq y ⟨hypos,
      (betaStationaryFun_eq_zero_iff_eval_betaCubic_eq_zero hypos hA hE hα₀ hα₁).mp hy0⟩⟩

/-- Indexed model form with global optimality: for every coordinate `i`, there is a unique
positive stationary point `t*` of `x ↦ qAlphaBeta a b c d s α (Function.update β i x)`, and `t*`
is the unique strict global maximizer on `(0, ∞)`. -/
theorem existsUnique_pos_root_beta_update {n : ℕ} (a b c d : ℝ) (s α : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) (i : Fin (n - 1))
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (hs : ∀ k, 0 ≤ s k)
    (hc : 1 < c) (hd : 0 < d) :
    ∃! t : ℝ, 0 < t ∧
      deriv (fun x ↦ qAlphaBeta a b c d s α (Function.update β i x)) t = 0 ∧
      betaStationaryFun c d (betaA α β i) (betaE α β i) (betaB α s i)
        (α ⟨i.val, by omega⟩) (α ⟨i.val + 1, by omega⟩) t = 0 ∧
      ∀ x : ℝ, 0 < x → x ≠ t →
        qAlphaBeta a b c d s α (Function.update β i x) <
          qAlphaBeta a b c d s α (Function.update β i t) := by
  have hA := betaA_pos hα hβ i
  have hE := betaE_pos hα hβ i
  have hB := betaB_nonneg (fun k ↦ (hα k).le) hs i
  have hBd : 0 < betaB α s i + d := by linarith
  set f : ℝ → ℝ := fun x ↦ qAlphaBeta a b c d s α (Function.update β i x)
  set g : ℝ → ℝ := betaStationaryFun c d (betaA α β i) (betaE α β i) (betaB α s i)
    (α ⟨i.val, by omega⟩) (α ⟨i.val + 1, by omega⟩)
  have hanti : StrictAntiOn g (Set.Ioi 0) :=
    strictAntiOn_betaStationaryFun hc hA hE (hα _) (hα _)
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x := fun x hx ↦
    hasDerivAt_qAlphaBeta_beta a b c d s α β i hα hβ hx
  obtain ⟨r, ⟨hrpos, hgr⟩, huniq⟩ :=
    existsUnique_pos_root_betaStationaryFun hc hBd hA hE (hα _) (hα _)
  have hmax : ∀ x : ℝ, 0 < x → x ≠ r → f x < f r := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn f (Set.Icc x r) := fun z hz ↦
        (hderiv z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt
      obtain ⟨u, hu, hmv⟩ :=
        exists_hasDerivAt_eq_slope f g hlt hcont fun z hz ↦ hderiv z (hx.trans hz.1)
      have hgu : 0 < g u := hgr ▸ hanti (hx.trans hu.1) hrpos hu.2
      have hmul : g u * (r - x) = f r - f x := by
        rw [hmv, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      nlinarith [sub_pos.mpr hlt]
    · have hcont : ContinuousOn f (Set.Icc r x) := fun z hz ↦
        (hderiv z (lt_of_lt_of_le hrpos hz.1)).continuousAt.continuousWithinAt
      obtain ⟨u, hu, hmv⟩ :=
        exists_hasDerivAt_eq_slope f g hgt hcont fun z hz ↦ hderiv z (hrpos.trans hz.1)
      have hgu : g u < 0 := hgr ▸ hanti hrpos (hrpos.trans hu.1) hu.1
      have hmul : g u * (x - r) = f x - f r := by
        rw [hmv, div_mul_cancel₀ _ (sub_pos.mpr hgt).ne']
      nlinarith [sub_pos.mpr hgt]
  exact ⟨r, ⟨hrpos, (hderiv r hrpos).deriv.trans hgr, hgr, hmax⟩,
    fun y ⟨hypos, _, hgy, _⟩ ↦ huniq y ⟨hypos, hgy⟩⟩

/-! ### Part 4: Three-Real-Root Structure & `Cubic.realRoot3` Identification -/

private lemma eval_betaCubic_neg_div_α₁ (c d A E B α₀ α₁ : ℝ) (hα₁ : α₁ ≠ 0) :
    (betaCubic c d A E B α₀ α₁).toPoly.eval (-(A / α₁)) = A * (E * α₁ - A * α₀) / α₁ := by
  rw [Cubic.eval_toPoly, betaCubic_a, betaCubic_b, betaCubic_c, betaCubic_d]
  field_simp [hα₁]; ring

private lemma eval_betaCubic_neg_div_α₀ (c d A E B α₀ α₁ : ℝ) (hα₀ : α₀ ≠ 0) :
    (betaCubic c d A E B α₀ α₁).toPoly.eval (-(E / α₀)) = E * (A * α₀ - E * α₁) / α₀ := by
  rw [Cubic.eval_toPoly, betaCubic_a, betaCubic_b, betaCubic_c, betaCubic_d]
  field_simp [hα₀]; ring

private lemma exists_root_Ioo_of_pos_neg {P : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn P (Set.Icc a b)) (hab : a < b) (ha : 0 < P a) (hb : P b < 0) :
    ∃ r : ℝ, a < r ∧ r < b ∧ P r = 0 := by
  obtain ⟨r, hrIcc, hr0⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  exact ⟨r, hrIcc.1.lt_of_ne' fun h ↦ by rw [h] at hr0; linarith,
    hrIcc.2.lt_of_ne fun h ↦ by rw [h] at hr0; linarith, hr0⟩

private lemma exists_two_neg_roots_of_lt {P : ℝ → ℝ} (hcont : Continuous P)
    {a b : ℝ} (hab : a < b) (hb0 : b < 0) (ha : P a < 0) (hb : 0 < P b) (h0 : P 0 < 0) :
    ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ r₂ < 0 ∧ P r₁ = 0 ∧ P r₂ = 0 := by
  obtain ⟨r₁, hr₁Icc, hr₁0⟩ := intermediate_value_Icc hab.le hcont.continuousOn ⟨ha.le, hb.le⟩
  have hr₁_lt : r₁ < b := hr₁Icc.2.lt_of_ne fun h ↦ by rw [h] at hr₁0; linarith
  obtain ⟨r₂, hr₂_gt, hr₂_lt0, hr₂0⟩ := exists_root_Ioo_of_pos_neg hcont.continuousOn hb0 hb h0
  exact ⟨r₁, r₂, hr₁_lt.trans hr₂_gt, hr₂_lt0, hr₁0, hr₂0⟩

/-- `betaCubic` always has three distinct real roots `r₁ < r₂ < 0 < r₃` under `c > 1`,
`B + d > 0`, and positive `A, E, α₀, α₁`. -/
theorem betaCubic_three_distinct_real_roots {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < 0 ∧ 0 < r₃ ∧
      (betaCubic c d A E B α₀ α₁).toPoly.eval r₁ = 0 ∧
      (betaCubic c d A E B α₀ α₁).toPoly.eval r₂ = 0 ∧
      (betaCubic c d A E B α₀ α₁).toPoly.eval r₃ = 0 := by
  set P := betaCubic c d A E B α₀ α₁
  obtain ⟨r₃, ⟨hr₃pos, hr₃0⟩, _⟩ := existsUnique_pos_root_betaCubic hc hBd hA hE hα₀ hα₁
  have hP0 : P.toPoly.eval 0 < 0 := by
    rw [Cubic.eval_toPoly, show P.a * 0 ^ 3 + P.b * 0 ^ 2 + P.c * 0 + P.d = P.d by ring]
    exact betaCubic_d_neg hc hA hE
  set s₁ : ℝ := A / α₁
  set s₂ : ℝ := E / α₀
  have hs₁ : 0 < s₁ := div_pos hA hα₁
  have hs₂ : 0 < s₂ := div_pos hE hα₀
  rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
  · have hdiff : 0 < E * α₁ - A * α₀ := by linarith [(div_lt_div_iff₀ hα₁ hα₀).mp hlt]
    have hPs₂ : P.toPoly.eval (-s₂) < 0 := by
      rw [eval_betaCubic_neg_div_α₀ c d A E B α₀ α₁ hα₀.ne']
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hE (by linarith)) hα₀
    have hPs₁ : 0 < P.toPoly.eval (-s₁) := by
      rw [eval_betaCubic_neg_div_α₁ c d A E B α₀ α₁ hα₁.ne']
      exact div_pos (mul_pos hA hdiff) hα₁
    obtain ⟨r₁, r₂, h12, h20, hr₁0, hr₂0⟩ :=
      exists_two_neg_roots_of_lt P.toPoly.continuous (by linarith) (by linarith) hPs₂ hPs₁ hP0
    exact ⟨r₁, r₂, r₃, h12, h20, hr₃pos, hr₁0, hr₂0, hr₃0⟩
  · have hA_eq : A = s₁ * α₁ := (div_mul_cancel₀ A hα₁.ne').symm
    have hE_eq : E = s₁ * α₀ := by rw [heq]; exact (div_mul_cancel₀ E hα₀.ne').symm
    have hfactor : ∀ t : ℝ, P.toPoly.eval t =
        2 * α₀ * α₁ * (t + s₁) *
          ((B + d) * t ^ 2 + ((B + d) * s₁ - c) * t - (c - 1) * s₁) := by
      intro t
      rw [Cubic.eval_toPoly, betaCubic_a, betaCubic_b, betaCubic_c, betaCubic_d, hA_eq, hE_eq]
      ring
    set Q : ℝ → ℝ := fun t ↦ (B + d) * t ^ 2 + ((B + d) * s₁ - c) * t - (c - 1) * s₁
    have hQ_neg : 0 < Q (-s₁) := by rw [show Q (-s₁) = s₁ by dsimp [Q]; ring]; exact hs₁
    have hQ_zero : Q 0 < 0 := by
      rw [show Q 0 = -(c - 1) * s₁ by dsimp [Q]; ring]; nlinarith [show 0 < c - 1 by linarith]
    have hQcont : ContinuousOn Q (Set.Icc (-s₁) 0) := by dsimp [Q]; fun_prop
    obtain ⟨r₂, hr₂_gt, hr₂_lt0, hr₂Q⟩ :=
      exists_root_Ioo_of_pos_neg hQcont (by linarith) hQ_neg hQ_zero
    exact ⟨-s₁, r₂, r₃, hr₂_gt, hr₂_lt0, hr₃pos, by rw [hfactor (-s₁)]; ring,
      by rw [hfactor r₂]; change 2 * α₀ * α₁ * (r₂ + s₁) * Q r₂ = 0; rw [hr₂Q, mul_zero], hr₃0⟩
  · have hdiff : 0 < A * α₀ - E * α₁ := by linarith [(div_lt_div_iff₀ hα₀ hα₁).mp hgt]
    have hPs₁ : P.toPoly.eval (-s₁) < 0 := by
      rw [eval_betaCubic_neg_div_α₁ c d A E B α₀ α₁ hα₁.ne']
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA (by linarith)) hα₁
    have hPs₂ : 0 < P.toPoly.eval (-s₂) := by
      rw [eval_betaCubic_neg_div_α₀ c d A E B α₀ α₁ hα₀.ne']
      exact div_pos (mul_pos hE hdiff) hα₀
    obtain ⟨r₁, r₂, h12, h20, hr₁0, hr₂0⟩ :=
      exists_two_neg_roots_of_lt P.toPoly.continuous (by linarith) (by linarith) hPs₁ hPs₂ hP0
    exact ⟨r₁, r₂, r₃, h12, h20, hr₃pos, hr₁0, hr₂0, hr₃0⟩

/-- The two smaller real roots of `betaCubic` are strictly ordered and strictly negative:
`realRoot1 < realRoot2 < 0`. -/
theorem betaCubic_realRoot1_lt_realRoot2_lt_zero {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    (betaCubic c d A E B α₀ α₁).realRoot1 < (betaCubic c d A E B α₀ α₁).realRoot2 ∧
      (betaCubic c d A E B α₀ α₁).realRoot2 < 0 := by
  obtain ⟨r₁, r₂, r₃, h12, h20, h03, hr₁, hr₂, hr₃⟩ :=
    betaCubic_three_distinct_real_roots hc hBd hA hE hα₀ hα₁
  obtain ⟨e1, e2, _⟩ := Cubic.eq_realRoots_of_lt_of_eval_eq_zero
    (betaCubic_a_pos hBd hα₀ hα₁) h12 (h20.trans h03) hr₁ hr₂ hr₃
  rw [← e1, ← e2]; exact ⟨h12, h20⟩

/-- The largest real root `Cubic.realRoot3` of `betaCubic` is strictly positive. -/
theorem betaCubic_realRoot3_pos {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    0 < (betaCubic c d A E B α₀ α₁).realRoot3 := by
  obtain ⟨r₁, r₂, r₃, h12, h20, h03, hr₁, hr₂, hr₃⟩ :=
    betaCubic_three_distinct_real_roots hc hBd hA hE hα₀ hα₁
  obtain ⟨_, _, e3⟩ := Cubic.eq_realRoots_of_lt_of_eval_eq_zero
    (betaCubic_a_pos hBd hα₀ hα₁) h12 (h20.trans h03) hr₁ hr₂ hr₃
  rw [← e3]; exact h03

/-- `betaCubic` has strictly positive cubic discriminant `discr > 0`. -/
theorem betaCubic_discr_pos {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    0 < (betaCubic c d A E B α₀ α₁).discr := by
  set P := betaCubic c d A E B α₀ α₁
  obtain ⟨r₁, r₂, r₃, h12, h20, h03, hr₁, hr₂, hr₃⟩ :=
    betaCubic_three_distinct_real_roots hc hBd hA hE hα₀ hα₁
  have ha : 0 < P.a := betaCubic_a_pos hBd hα₀ hα₁
  let R : Cubic ℝ :=
    ⟨P.a, P.a * -(r₁ + r₂ + r₃), P.a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃), P.a * -(r₁ * r₂ * r₃)⟩
  have hR_eval : ∀ z : ℝ, R.toPoly.eval z = P.a * (z - r₁) * (z - r₂) * (z - r₃) := fun z ↦ by
    rw [Cubic.eval_toPoly]; dsimp [R]; ring
  set u := P.b - R.b; set v := P.c - R.c; set m := P.d - R.d
  have hdiff : ∀ z : ℝ, u * z ^ 2 + v * z + m = P.toPoly.eval z - R.toPoly.eval z := fun z ↦ by
    simp only [u, v, m, R, Cubic.eval_toPoly]; ring
  have hq₁ : u * r₁ ^ 2 + v * r₁ + m = 0 := by rw [hdiff, hr₁, hR_eval]; ring
  have hq₂ : u * r₂ ^ 2 + v * r₂ + m = 0 := by rw [hdiff, hr₂, hR_eval]; ring
  have hq₃ : u * r₃ ^ 2 + v * r₃ + m = 0 := by rw [hdiff, hr₃, hR_eval]; ring
  have h23 : r₂ < r₃ := h20.trans h03
  have h13 : r₁ < r₃ := h12.trans h23
  have hl12 : u * (r₁ + r₂) + v = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h12.ne) (by linear_combination hq₁ - hq₂)
  have hl23 : u * (r₂ + r₃) + v = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h23.ne) (by linear_combination hq₂ - hq₃)
  have hu : u = 0 := mul_left_cancel₀ (sub_ne_zero.mpr h13.ne) (by linear_combination hl12 - hl23)
  have hv : v = 0 := by linear_combination hl12 - (r₁ + r₂) * hu
  have hm : m = 0 := by linear_combination hq₁ - r₁ ^ 2 * hu - r₁ * hv
  have hdisc : P.discr = (P.a ^ 2 * (r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
    have hmk : P = ⟨P.a, P.b, P.c, P.d⟩ := rfl
    rw [hmk, Cubic.discr_mk, sub_eq_zero.mp hu, sub_eq_zero.mp hv, sub_eq_zero.mp hm]; ring
  rw [hdisc]
  exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha.ne')
    (sub_ne_zero.mpr h12.ne)) (sub_ne_zero.mpr h13.ne)) (sub_ne_zero.mpr h23.ne))

/-- `Cubic.realRoot3` is the unique positive real root of `betaCubic`. -/
theorem betaCubic_realRoot3_is_unique_pos_root {c d A E B α₀ α₁ t : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (ht : 0 < t) :
    (betaCubic c d A E B α₀ α₁).toPoly.eval t = 0 ↔
      t = (betaCubic c d A E B α₀ α₁).realRoot3 := by
  set P := betaCubic c d A E B α₀ α₁
  have ha : 0 < P.a := betaCubic_a_pos hBd hα₀ hα₁
  have hdisc : 0 < P.discr := betaCubic_discr_pos hc hBd hA hE hα₀ hα₁
  have hΔ₀ : 0 < P.deltaZero := Cubic.deltaZero_pos_of_discr_pos ha.ne' hdisc
  have hr12 := betaCubic_realRoot1_lt_realRoot2_lt_zero hc hBd hA hE hα₀ hα₁
  rw [Cubic.eval_toPoly_eq_zero_iff ha hdisc.le hΔ₀]
  refine ⟨?_, fun h ↦ Or.inr (Or.inr h)⟩
  rintro (rfl | rfl | rfl)
  · linarith
  · linarith
  · rfl

/-- `Cubic.realRoot3` is the unique positive root of `betaStationaryFun`. -/
theorem betaStationaryFun_eq_zero_iff_eq_realRoot3 {c d A E B α₀ α₁ t : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (ht : 0 < t) :
    betaStationaryFun c d A E B α₀ α₁ t = 0 ↔
      t = (betaCubic c d A E B α₀ α₁).realRoot3 := by
  rw [betaStationaryFun_eq_zero_iff_eval_betaCubic_eq_zero ht hA hE hα₀ hα₁,
    betaCubic_realRoot3_is_unique_pos_root hc hBd hA hE hα₀ hα₁ ht]

/-! ### Part 5: Depressed Cubic & Cardano's Formula over `ℂ` -/

/-- Depressed cubic linear coefficient `p = (3 a c - b²) / (3 a²)`. -/
noncomputable def depressedP (P : Cubic ℝ) : ℝ :=
  (3 * P.a * P.c - P.b ^ 2) / (3 * P.a ^ 2)

/-- Definitional unfolding of `depressedP`. -/
theorem depressedP_def (P : Cubic ℝ) :
    depressedP P = (3 * P.a * P.c - P.b ^ 2) / (3 * P.a ^ 2) := by rfl

/-- Depressed cubic constant term `q = (27 a² d - 9 a b c + 2 b³) / (27 a³)`. -/
noncomputable def depressedQ (P : Cubic ℝ) : ℝ :=
  (27 * P.a ^ 2 * P.d - 9 * P.a * P.b * P.c + 2 * P.b ^ 3) / (27 * P.a ^ 3)

/-- Definitional unfolding of `depressedQ`. -/
theorem depressedQ_def (P : Cubic ℝ) :
    depressedQ P = (27 * P.a ^ 2 * P.d - 9 * P.a * P.b * P.c + 2 * P.b ^ 3) / (27 * P.a ^ 3) := by
  rfl

/-- Cardano discriminant `Δ = (q / 2)² + (p / 3)³`. -/
noncomputable def cardanoDelta (P : Cubic ℝ) : ℝ :=
  (depressedQ P / 2) ^ 2 + (depressedP P / 3) ^ 3

/-- Definitional unfolding of `cardanoDelta`. -/
theorem cardanoDelta_def (P : Cubic ℝ) :
    cardanoDelta P = (depressedQ P / 2) ^ 2 + (depressedP P / 3) ^ 3 := by rfl

/-- Primitive cube root of unity `ω = (-1 + i √3) / 2`. -/
noncomputable def omegaC : ℂ :=
  (-1 + Complex.I * Real.sqrt 3) / 2

/-- Definitional unfolding of `omegaC`. -/
theorem omegaC_def : omegaC = (-1 + Complex.I * Real.sqrt 3) / 2 := by rfl

/-- `ω³ = 1`. -/
theorem omegaC_cubed : omegaC ^ 3 = 1 := by
  rw [omegaC_def]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
  have h3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℂ) := by rw [pow_succ, hsq]
  ring_nf; rw [hsq, hI, hI3, h3]; ring

/-- Minimal polynomial identity `1 + ω + ω² = 0`. -/
theorem one_add_omegaC_add_sq : 1 + omegaC + omegaC ^ 2 = 0 := by
  rw [omegaC_def]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  ring_nf; rw [hsq, Complex.I_sq]; ring

/-- Depressed-cubic shift identity: shifting by `-b / (3 a)` puts any cubic with `a ≠ 0` into
depressed form `a (y³ + p y + q)`. -/
theorem depressed_cubic_shift {P : Cubic ℝ} (ha : P.a ≠ 0) (y : ℝ) :
    P.toPoly.eval (y - P.b / (3 * P.a)) = P.a * (y ^ 3 + depressedP P * y + depressedQ P) := by
  rw [Cubic.eval_toPoly, depressedP_def, depressedQ_def]
  field_simp [ha]; ring

/-- Cardano's complex root theorem: given compatible cube roots `u, v` of `-q/2 ± w` with
`u v = -p/3`, the three Cardano expressions `r₁, r₂, r₃` are roots of `P.toPoly` over `ℂ` and
yield its complete linear factorization. -/
theorem cardano_complex_roots {P : Cubic ℝ} (ha : P.a ≠ 0) {u v w : ℂ}
    (hu : u ^ 3 = -(depressedQ P : ℂ) / 2 + w)
    (hv : v ^ 3 = -(depressedQ P : ℂ) / 2 - w)
    (huv : u * v = -(depressedP P : ℂ) / 3) :
    let shift : ℂ := (P.b : ℂ) / (3 * (P.a : ℂ))
    let r₁ : ℂ := u + v - shift
    let r₂ : ℂ := omegaC * u + omegaC ^ 2 * v - shift
    let r₃ : ℂ := omegaC ^ 2 * u + omegaC * v - shift
    Polynomial.aeval r₁ P.toPoly = 0 ∧
    Polynomial.aeval r₂ P.toPoly = 0 ∧
    Polynomial.aeval r₃ P.toPoly = 0 ∧
    P.toPoly.map (algebraMap ℝ ℂ) =
      C (P.a : ℂ) * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  intro shift r₁ r₂ r₃
  have hω3 := omegaC_cubed
  have hωsum := one_add_omegaC_add_sq
  have hω4 : omegaC ^ 4 = omegaC := by rw [pow_succ, hω3, one_mul]
  have hsum_uv : u ^ 3 + v ^ 3 = -(depressedQ P : ℂ) := by linear_combination hu + hv
  set y₁ : ℂ := u + v
  set y₂ : ℂ := omegaC * u + omegaC ^ 2 * v
  set y₃ : ℂ := omegaC ^ 2 * u + omegaC * v
  have hysum : y₁ + y₂ + y₃ = 0 := by dsimp [y₁, y₂, y₃]; linear_combination (u + v) * hωsum
  have hy2 : y₁ * y₂ + y₁ * y₃ + y₂ * y₃ = (depressedP P : ℂ) := by
    have hexp : y₁ * y₂ + y₁ * y₃ + y₂ * y₃ =
        (u ^ 2 + v ^ 2) * (omegaC + omegaC ^ 2 + omegaC ^ 3) +
        u * v * (omegaC ^ 4 + omegaC ^ 2 + 2 * omegaC + 2 * omegaC ^ 2) := by
      dsimp [y₁, y₂, y₃]; ring
    rw [hexp, hω3, hω4]
    linear_combination (u ^ 2 + v ^ 2) * hωsum + 3 * u * v * hωsum - 3 * huv
  have hy3 : y₁ * y₂ * y₃ = -(depressedQ P : ℂ) := by
    have hexp : y₁ * y₂ * y₃ = u ^ 3 * omegaC ^ 3 + v ^ 3 * omegaC ^ 3 +
        u ^ 2 * v * (omegaC ^ 4 + omegaC ^ 2 + omegaC ^ 3) +
        u * v ^ 2 * (omegaC ^ 4 + omegaC ^ 2 + omegaC ^ 3) := by dsimp [y₁, y₂, y₃]; ring
    rw [hexp, hω3, hω4]
    linear_combination hsum_uv + (u ^ 2 * v + u * v ^ 2) * hωsum
  have haC : (P.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have he1 : r₁ + r₂ + r₃ = -(P.b : ℂ) / (P.a : ℂ) := by
    have haux : r₁ + r₂ + r₃ = (y₁ + y₂ + y₃) - 3 * shift := by
      dsimp [r₁, r₂, r₃, y₁, y₂, y₃]; ring
    rw [haux, hysum]; dsimp [shift]; field_simp [haC]; ring
  have he2 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = (P.c : ℂ) / (P.a : ℂ) := by
    have haux : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ =
        (y₁ * y₂ + y₁ * y₃ + y₂ * y₃) - 2 * shift * (y₁ + y₂ + y₃) + 3 * shift ^ 2 := by
      dsimp [r₁, r₂, r₃, y₁, y₂, y₃]; ring
    rw [haux, hy2, hysum, depressedP_def]; dsimp [shift]; push_cast; field_simp [haC]; ring
  have he3 : r₁ * r₂ * r₃ = -(P.d : ℂ) / (P.a : ℂ) := by
    have haux : r₁ * r₂ * r₃ =
        y₁ * y₂ * y₃ - shift * (y₁ * y₂ + y₁ * y₃ + y₂ * y₃) +
        shift ^ 2 * (y₁ + y₂ + y₃) - shift ^ 3 := by dsimp [r₁, r₂, r₃, y₁, y₂, y₃]; ring
    rw [haux, hy3, hy2, hysum, depressedP_def, depressedQ_def]
    dsimp [shift]; push_cast; field_simp [haC]; ring
  have hfac : P.toPoly.map (algebraMap ℝ ℂ) =
      C (P.a : ℂ) * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    have hpoly : P.toPoly = C P.a * X ^ 3 + C P.b * X ^ 2 + C P.c * X + C P.d := by
      ext n; rcases n with _ | _ | _ | _ | n <;> simp [Cubic.toPoly, coeff_C, coeff_X]
    have hRHS : C (P.a : ℂ) * (X - C r₁) * (X - C r₂) * (X - C r₃) =
        C (P.a : ℂ) * X ^ 3 + C (-(P.a : ℂ) * (r₁ + r₂ + r₃)) * X ^ 2 +
        C ((P.a : ℂ) * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) * X +
        C (-(P.a : ℂ) * (r₁ * r₂ * r₃)) := by simp only [map_neg, map_mul, map_add]; ring
    rw [hpoly, hRHS]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Complex.coe_algebraMap]
    rw [he1, he2, he3]
    have h1 : -(P.a : ℂ) * (-(P.b : ℂ) / (P.a : ℂ)) = (P.b : ℂ) := by field_simp [haC]
    have h2 : (P.a : ℂ) * ((P.c : ℂ) / (P.a : ℂ)) = (P.c : ℂ) := by field_simp [haC]
    have h3 : -(P.a : ℂ) * (-(P.d : ℂ) / (P.a : ℂ)) = (P.d : ℂ) := by field_simp [haC]
    rw [h1, h2, h3]
  have haeval : ∀ z : ℂ, Polynomial.aeval z P.toPoly =
      (P.toPoly.map (algebraMap ℝ ℂ)).eval z := fun z ↦ by
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  refine ⟨?_, ?_, ?_, hfac⟩ <;> simp [haeval, hfac]

private lemma exists_complex_pow_root (n : ℕ) (hn : n ≠ 0) (z : ℂ) : ∃ u : ℂ, u ^ n = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz, zero_pow hn]⟩
  · refine ⟨Complex.exp (Complex.log z / n), ?_⟩
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), Complex.exp_log hz]

/-- Existence of compatible Cardano complex cube roots `(u, v, w)` for every real cubic `P`. -/
theorem exists_cardano_compatible_cubeRoots (P : Cubic ℝ) :
    ∃ u v w : ℂ,
      w ^ 2 = (cardanoDelta P : ℂ) ∧
      u ^ 3 = -(depressedQ P : ℂ) / 2 + w ∧
      v ^ 3 = -(depressedQ P : ℂ) / 2 - w ∧
      u * v = -(depressedP P : ℂ) / 3 := by
  obtain ⟨w, hw⟩ := exists_complex_pow_root 2 (by norm_num) (cardanoDelta P : ℂ)
  have hprod : (-(depressedQ P : ℂ) / 2 + w) * (-(depressedQ P : ℂ) / 2 - w) =
      (-(depressedP P : ℂ) / 3) ^ 3 := by
    have hΔ : (cardanoDelta P : ℂ) =
        ((depressedQ P : ℂ) / 2) ^ 2 + ((depressedP P : ℂ) / 3) ^ 3 := by
      rw [cardanoDelta_def]; push_cast; rfl
    linear_combination -hw - hΔ
  by_cases hplus : -(depressedQ P : ℂ) / 2 + w = 0
  · obtain ⟨v, hv⟩ := exists_complex_pow_root 3 (by norm_num) (-(depressedQ P : ℂ) / 2 - w)
    have hp0 : -(depressedP P : ℂ) / 3 = 0 := by
      rw [hplus, zero_mul] at hprod
      exact (pow_eq_zero_iff (show 3 ≠ 0 by norm_num)).mp hprod.symm
    exact ⟨0, v, w, hw, by simp [hplus], hv, by simp [hp0]⟩
  · obtain ⟨u, hu⟩ := exists_complex_pow_root 3 (by norm_num) (-(depressedQ P : ℂ) / 2 + w)
    have hu0 : u ≠ 0 := fun h ↦ by
      rw [h] at hu; simp only [zero_pow (show 3 ≠ 0 by norm_num)] at hu; exact hplus hu.symm
    refine ⟨u, (-(depressedP P : ℂ) / 3) / u, w, hw, hu, ?_, mul_div_cancel₀ _ hu0⟩
    rw [div_pow, hu]
    apply mul_left_cancel₀ hplus
    rw [mul_div_cancel₀ _ hplus]
    exact hprod.symm

/-- Exact algebraic identity relating Cardano's discriminant `Δ = (q/2)² + (p/3)³` to
`Cubic.discr`: `cardanoDelta P = -P.discr / (108 * P.a⁴)` whenever `P.a ≠ 0`. -/
theorem cardanoDelta_eq_neg_discr_div {P : Cubic ℝ} (ha : P.a ≠ 0) :
    cardanoDelta P = -P.discr / (108 * P.a ^ 4) := by
  have hdisc : P.discr = (⟨P.a, P.b, P.c, P.d⟩ : Cubic ℝ).discr := rfl
  rw [cardanoDelta_def, depressedP_def, depressedQ_def, hdisc, Cubic.discr_mk]
  field_simp [ha]
  ring

/-- `betaCubic` always lies in the three-real-root casus irreducibilis regime `cardanoDelta < 0`
under `c > 1`, `B + d > 0`, and positive `A, E, α₀, α₁`. -/
theorem betaCubic_cardanoDelta_neg {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    cardanoDelta (betaCubic c d A E B α₀ α₁) < 0 := by
  set P := betaCubic c d A E B α₀ α₁
  have ha : 0 < P.a := betaCubic_a_pos hBd hα₀ hα₁
  have hdisc : 0 < P.discr := betaCubic_discr_pos hc hBd hA hE hα₀ hα₁
  rw [cardanoDelta_eq_neg_discr_div ha.ne']
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hdisc) (by positivity)

private lemma set_triple_eq_of_mem_of_ne {α : Type*} {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (ha₁ : a₁ ∈ ({b₁, b₂, b₃} : Set α))
    (ha₂ : a₂ ∈ ({b₁, b₂, b₃} : Set α))
    (ha₃ : a₃ ∈ ({b₁, b₂, b₃} : Set α)) :
    ({b₁, b₂, b₃} : Set α) = {a₁, a₂, a₃} := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha₁ ha₂ ha₃
  rcases ha₁ with rfl | rfl | rfl <;>
    rcases ha₂ with rfl | rfl | rfl <;>
    rcases ha₃ with rfl | rfl | rfl <;>
    first
    | exact absurd rfl h12
    | exact absurd rfl h13
    | exact absurd rfl h23
    | rfl
    | (ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff];
        constructor <;> rintro (rfl | rfl | rfl) <;> simp)

/-- Direct bridge between Cardano's complex root formula and the ordered real roots of
`betaCubic`: for any compatible cube roots `(u, v, w)`, the Cardano root set `{r₁, r₂, r₃}`
coincides with `{realRoot1, realRoot2, realRoot3}` embedded in `ℂ`, and `realRoot3` is the
unique positive real member. -/
theorem betaCubic_cardano_roots_eq_realRoots {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    {u v w : ℂ}
    (hu : u ^ 3 = -(depressedQ (betaCubic c d A E B α₀ α₁) : ℂ) / 2 + w)
    (hv : v ^ 3 = -(depressedQ (betaCubic c d A E B α₀ α₁) : ℂ) / 2 - w)
    (huv : u * v = -(depressedP (betaCubic c d A E B α₀ α₁) : ℂ) / 3) :
    let P := betaCubic c d A E B α₀ α₁
    let shift : ℂ := (P.b : ℂ) / (3 * (P.a : ℂ))
    let r₁ : ℂ := u + v - shift
    let r₂ : ℂ := omegaC * u + omegaC ^ 2 * v - shift
    let r₃ : ℂ := omegaC ^ 2 * u + omegaC * v - shift
    ({r₁, r₂, r₃} : Set ℂ) = {(P.realRoot1 : ℂ), (P.realRoot2 : ℂ), (P.realRoot3 : ℂ)} ∧
      (∀ r ∈ ({r₁, r₂, r₃} : Set ℂ),
        (∃ t : ℝ, 0 < t ∧ r = (t : ℂ)) ↔ r = (P.realRoot3 : ℂ)) := by
  intro P shift r₁ r₂ r₃
  have ha : 0 < P.a := betaCubic_a_pos hBd hα₀ hα₁
  have haC : (P.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hdisc : 0 < P.discr := betaCubic_discr_pos hc hBd hA hE hα₀ hα₁
  have hΔ₀ : 0 < P.deltaZero := Cubic.deltaZero_pos_of_discr_pos ha.ne' hdisc
  have hr12 := betaCubic_realRoot1_lt_realRoot2_lt_zero hc hBd hA hE hα₀ hα₁
  have hr3pos : 0 < P.realRoot3 := betaCubic_realRoot3_pos hc hBd hA hE hα₀ hα₁
  obtain ⟨_, _, _, hfac⟩ := cardano_complex_roots ha.ne' hu hv huv
  have hmem_of_eval : ∀ z : ℝ, P.toPoly.eval z = 0 → (z : ℂ) ∈ ({r₁, r₂, r₃} : Set ℂ) := by
    intro z hz
    have hev : (P.toPoly.map (algebraMap ℝ ℂ)).eval (z : ℂ) = 0 := by
      rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_hom, hz, map_zero]
    rw [hfac] at hev
    simp only [eval_mul, eval_C, eval_sub, eval_X, mul_eq_zero, sub_eq_zero, haC, false_or,
      or_assoc] at hev
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hev
  have hmem1 : (P.realRoot1 : ℂ) ∈ ({r₁, r₂, r₃} : Set ℂ) :=
    hmem_of_eval P.realRoot1 (Cubic.eval_toPoly_realRoot1 ha hdisc.le hΔ₀)
  have hmem2 : (P.realRoot2 : ℂ) ∈ ({r₁, r₂, r₃} : Set ℂ) :=
    hmem_of_eval P.realRoot2 (Cubic.eval_toPoly_realRoot2 ha hdisc.le hΔ₀)
  have hmem3 : (P.realRoot3 : ℂ) ∈ ({r₁, r₂, r₃} : Set ℂ) :=
    hmem_of_eval P.realRoot3 (Cubic.eval_toPoly_realRoot3 ha hdisc.le hΔ₀)
  have hne12 : (P.realRoot1 : ℂ) ≠ (P.realRoot2 : ℂ) :=
    fun h ↦ hr12.1.ne (Complex.ofReal_inj.mp h)
  have hne13 : (P.realRoot1 : ℂ) ≠ (P.realRoot3 : ℂ) :=
    fun h ↦ (hr12.1.trans (hr12.2.trans hr3pos)).ne (Complex.ofReal_inj.mp h)
  have hne23 : (P.realRoot2 : ℂ) ≠ (P.realRoot3 : ℂ) :=
    fun h ↦ (hr12.2.trans hr3pos).ne (Complex.ofReal_inj.mp h)
  have hset : ({r₁, r₂, r₃} : Set ℂ) =
      {(P.realRoot1 : ℂ), (P.realRoot2 : ℂ), (P.realRoot3 : ℂ)} :=
    set_triple_eq_of_mem_of_ne hne12 hne13 hne23 hmem1 hmem2 hmem3
  refine ⟨hset, fun r hr ↦ ?_⟩
  rw [hset] at hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  refine ⟨fun ⟨t, ht, hrt⟩ ↦ ?_, fun h ↦ ⟨P.realRoot3, hr3pos, h⟩⟩
  rcases hr with rfl | rfl | rfl
  · have h := Complex.ofReal_inj.mp hrt; linarith [hr12.1, hr12.2]
  · have h := Complex.ofReal_inj.mp hrt; linarith [hr12.2]
  · rfl

/-- Existence of compatible Cardano complex cube roots `(u, v, w)` for `betaCubic`, recovering
the exact three real roots `{realRoot1, realRoot2, realRoot3}` and uniquely selecting
`realRoot3` as the positive real root. -/
theorem exists_cardano_unique_pos_real_root_betaCubic {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    let P := betaCubic c d A E B α₀ α₁
    let shift : ℂ := (P.b : ℂ) / (3 * (P.a : ℂ))
    ∃ u v w : ℂ,
      w ^ 2 = (cardanoDelta P : ℂ) ∧
      u ^ 3 = -(depressedQ P : ℂ) / 2 + w ∧
      v ^ 3 = -(depressedQ P : ℂ) / 2 - w ∧
      u * v = -(depressedP P : ℂ) / 3 ∧
      let r₁ : ℂ := u + v - shift
      let r₂ : ℂ := omegaC * u + omegaC ^ 2 * v - shift
      let r₃ : ℂ := omegaC ^ 2 * u + omegaC * v - shift
      ({r₁, r₂, r₃} : Set ℂ) = {(P.realRoot1 : ℂ), (P.realRoot2 : ℂ), (P.realRoot3 : ℂ)} ∧
      (∀ r ∈ ({r₁, r₂, r₃} : Set ℂ),
        (∃ t : ℝ, 0 < t ∧ r = (t : ℂ)) ↔ r = (P.realRoot3 : ℂ)) := by
  intro P shift
  obtain ⟨u, v, w, hw, hu, hv, huv⟩ := exists_cardano_compatible_cubeRoots P
  obtain ⟨hset, huniq⟩ :=
    betaCubic_cardano_roots_eq_realRoots hc hBd hA hE hα₀ hα₁ hu hv huv
  exact ⟨u, v, w, hw, hu, hv, huv, hset, huniq⟩

/-- Canonical complex square root of `cardanoDelta P`, equal to `√Δ` for `Δ ≥ 0` and
`i √(-Δ)` in the casus irreducibilis `Δ < 0`. -/
noncomputable def cardanoSqrtDelta (P : Cubic ℝ) : ℂ :=
  if 0 ≤ cardanoDelta P then (Real.sqrt (cardanoDelta P) : ℂ)
  else Complex.I * (Real.sqrt (-cardanoDelta P) : ℂ)

/-- Definitional unfolding of `cardanoSqrtDelta`. -/
theorem cardanoSqrtDelta_def (P : Cubic ℝ) :
    cardanoSqrtDelta P =
      if 0 ≤ cardanoDelta P then (Real.sqrt (cardanoDelta P) : ℂ)
      else Complex.I * (Real.sqrt (-cardanoDelta P) : ℂ) := by rfl

/-- `cardanoSqrtDelta P` always squares to `(cardanoDelta P : ℂ)`. -/
theorem cardanoSqrtDelta_sq (P : Cubic ℝ) :
    cardanoSqrtDelta P ^ 2 = (cardanoDelta P : ℂ) := by
  rw [cardanoSqrtDelta_def]
  split_ifs with h
  · exact_mod_cast Real.sq_sqrt h
  · have hneg : 0 ≤ -cardanoDelta P := by linarith
    have hsq : (Real.sqrt (-cardanoDelta P) : ℂ) ^ 2 = (-cardanoDelta P : ℂ) := by
      exact_mod_cast Real.sq_sqrt hneg
    calc
      (Complex.I * (Real.sqrt (-cardanoDelta P) : ℂ)) ^ 2
          = Complex.I ^ 2 * (Real.sqrt (-cardanoDelta P) : ℂ) ^ 2 := by ring
      _ = (-1) * (-cardanoDelta P : ℂ) := by rw [Complex.I_sq, hsq]
      _ = (cardanoDelta P : ℂ) := by ring

/-- Principal complex cube root `z^(1/3) = exp(log z / 3)` (with `0^(1/3) = 0`). -/
noncomputable def cardanoCbrt (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp (Complex.log z / 3)

/-- Definitional unfolding of `cardanoCbrt`. -/
theorem cardanoCbrt_def (z : ℂ) :
    cardanoCbrt z = if z = 0 then 0 else Complex.exp (Complex.log z / 3) := by rfl

/-- `(cardanoCbrt z)³ = z` for all `z : ℂ`. -/
theorem cardanoCbrt_pow_three (z : ℂ) : cardanoCbrt z ^ 3 = z := by
  rw [cardanoCbrt_def]
  split_ifs with hz
  · simp [hz]
  · rw [← Complex.exp_nat_mul]
    have hmul : (3 : ℕ) * (Complex.log z / 3) = Complex.log z := by
      push_cast; exact mul_div_cancel₀ _ (by norm_num)
    rw [hmul, Complex.exp_log hz]

/-- `cardanoCbrt` commutes with complex conjugation away from the branch cut `(-∞, 0)`. -/
theorem cardanoCbrt_conj {z : ℂ} (hz : z.arg ≠ Real.pi) :
    cardanoCbrt (star z) = star (cardanoCbrt z) := by
  rw [cardanoCbrt_def, cardanoCbrt_def]
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hsz0 : star z ≠ 0 := by simpa using hz0
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsz0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz0)]
    change Complex.exp (Complex.log ((starRingEnd ℂ) z) / 3) =
      (starRingEnd ℂ) (Complex.exp (Complex.log z / 3))
    rw [Complex.log_conj z hz, ← Complex.exp_conj]
    congr 1
    rw [map_div₀, map_ofNat]

/-- Principal Cardano cube root `u = ∛(-q/2 + √Δ)`. -/
noncomputable def cardanoU (P : Cubic ℝ) : ℂ :=
  cardanoCbrt (-(depressedQ P : ℂ) / 2 + cardanoSqrtDelta P)

/-- Definitional unfolding of `cardanoU`. -/
theorem cardanoU_def (P : Cubic ℝ) :
    cardanoU P = cardanoCbrt (-(depressedQ P : ℂ) / 2 + cardanoSqrtDelta P) := by rfl

/-- Principal Cardano cube root `v = ∛(-q/2 - √Δ)`. -/
noncomputable def cardanoV (P : Cubic ℝ) : ℂ :=
  cardanoCbrt (-(depressedQ P : ℂ) / 2 - cardanoSqrtDelta P)

/-- Definitional unfolding of `cardanoV`. -/
theorem cardanoV_def (P : Cubic ℝ) :
    cardanoV P = cardanoCbrt (-(depressedQ P : ℂ) / 2 - cardanoSqrtDelta P) := by rfl

/-- First explicit Cardano root formula `β^(1) = u + v - b / (3 a)` (`\eqref{posterior_beta}`). -/
noncomputable def cardanoRoot₁ (P : Cubic ℝ) : ℂ :=
  cardanoU P + cardanoV P - (P.b : ℂ) / (3 * (P.a : ℂ))

/-- Definitional unfolding of `cardanoRoot₁`. -/
theorem cardanoRoot₁_def (P : Cubic ℝ) :
    cardanoRoot₁ P = cardanoU P + cardanoV P - (P.b : ℂ) / (3 * (P.a : ℂ)) := by rfl

/-- Second explicit Cardano root formula `β^(2) = ω u + ω² v - b / (3 a)`
(`\eqref{posterior_beta}`). -/
noncomputable def cardanoRoot₂ (P : Cubic ℝ) : ℂ :=
  omegaC * cardanoU P + omegaC ^ 2 * cardanoV P - (P.b : ℂ) / (3 * (P.a : ℂ))

/-- Definitional unfolding of `cardanoRoot₂`. -/
theorem cardanoRoot₂_def (P : Cubic ℝ) :
    cardanoRoot₂ P =
      omegaC * cardanoU P + omegaC ^ 2 * cardanoV P - (P.b : ℂ) / (3 * (P.a : ℂ)) := by rfl

/-- Third explicit Cardano root formula `β^(3) = ω² u + ω v - b / (3 a)`
(`\eqref{posterior_beta}`). -/
noncomputable def cardanoRoot₃ (P : Cubic ℝ) : ℂ :=
  omegaC ^ 2 * cardanoU P + omegaC * cardanoV P - (P.b : ℂ) / (3 * (P.a : ℂ))

/-- Definitional unfolding of `cardanoRoot₃`. -/
theorem cardanoRoot₃_def (P : Cubic ℝ) :
    cardanoRoot₃ P =
      omegaC ^ 2 * cardanoU P + omegaC * cardanoV P - (P.b : ℂ) / (3 * (P.a : ℂ)) := by rfl

private lemma cardanoRadicand_im_pos {P : Cubic ℝ} (hΔ : cardanoDelta P < 0) :
    0 < (-(depressedQ P : ℂ) / 2 + cardanoSqrtDelta P).im := by
  rw [cardanoSqrtDelta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hΔ))]
  simp only [Complex.add_im, Complex.div_ofNat_im, Complex.neg_im, Complex.ofReal_im, neg_zero,
    zero_div, Complex.mul_im, Complex.I_re, Complex.ofReal_re, mul_zero, Complex.I_im, one_mul,
    zero_add]
  exact Real.sqrt_pos.mpr (neg_pos.mpr hΔ)

private lemma cardanoRadicand_conj {P : Cubic ℝ} (hΔ : cardanoDelta P < 0) :
    star (-(depressedQ P : ℂ) / 2 + cardanoSqrtDelta P) =
      -(depressedQ P : ℂ) / 2 - cardanoSqrtDelta P := by
  rw [cardanoSqrtDelta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hΔ))]
  apply Complex.ext
  · simp
  · simp

/-- In the casus irreducibilis `Δ < 0`, the principal complex cube roots `u` and `v` are complex
conjugates: `v = star u`. -/
theorem cardanoV_eq_star_cardanoU_of_cardanoDelta_neg {P : Cubic ℝ} (hΔ : cardanoDelta P < 0) :
    cardanoV P = star (cardanoU P) := by
  have hzim := cardanoRadicand_im_pos hΔ
  have harg : (-(depressedQ P : ℂ) / 2 + cardanoSqrtDelta P).arg ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr (Or.inr hzim.ne')).ne
  rw [cardanoV_def, cardanoU_def, ← cardanoRadicand_conj hΔ, cardanoCbrt_conj harg]

/-- In the casus irreducibilis `Δ < 0`, the principal complex cube roots `u = ∛(-q/2 + √Δ)` and
`v = ∛(-q/2 - √Δ)` automatically satisfy Cardano's compatibility condition `u v = -p / 3`. -/
theorem cardanoUV_eq_of_cardanoDelta_neg {P : Cubic ℝ} (hΔ : cardanoDelta P < 0) :
    cardanoU P * cardanoV P = -(depressedP P : ℂ) / 3 := by
  set z : ℂ := -(depressedQ P : ℂ) / 2 + cardanoSqrtDelta P
  have hv : cardanoV P = star (cardanoU P) := cardanoV_eq_star_cardanoU_of_cardanoDelta_neg hΔ
  have huv_norm : cardanoU P * cardanoV P = (Complex.normSq (cardanoU P) : ℂ) := by
    rw [hv, Complex.star_def, Complex.mul_conj]
  have hz_conj : z * star z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hpow : (cardanoU P * cardanoV P) ^ 3 = (Complex.normSq z : ℂ) := by
    rw [mul_pow, cardanoU_def, cardanoCbrt_pow_three, hv, ← star_pow,
      cardanoU_def, cardanoCbrt_pow_three, ← hz_conj]
  have hz_norm : Complex.normSq z = (-depressedP P / 3) ^ 3 := by
    have hsqrt : cardanoSqrtDelta P = Complex.I * (Real.sqrt (-cardanoDelta P) : ℂ) := by
      rw [cardanoSqrtDelta_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hΔ))]
    have hz_re : z.re = -depressedQ P / 2 := by
      dsimp [z]; rw [hsqrt]; simp
    have hz_im : z.im = Real.sqrt (-cardanoDelta P) := by
      dsimp [z]; rw [hsqrt]; simp
    rw [Complex.normSq_apply, hz_re, hz_im, ← sq, ← sq, Real.sq_sqrt (neg_pos.mpr hΔ).le,
      cardanoDelta_def]
    ring
  rw [huv_norm, hz_norm] at hpow
  have hreal : Complex.normSq (cardanoU P) ^ 3 = (-depressedP P / 3) ^ 3 := by
    exact_mod_cast hpow
  have hnsq : Complex.normSq (cardanoU P) = -depressedP P / 3 :=
    (by decide : Odd 3).strictMono_pow.injective hreal
  rw [huv_norm, hnsq]
  push_cast
  ring

private lemma cardanoU_im_bounds {P : Cubic ℝ} (hΔ : cardanoDelta P < 0) :
    0 < (cardanoU P).im ∧ (cardanoU P).im < Real.sqrt 3 * (cardanoU P).re := by
  set z : ℂ := -(depressedQ P : ℂ) / 2 + cardanoSqrtDelta P
  have hzim : 0 < z.im := cardanoRadicand_im_pos hΔ
  have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hzim; simp at hzim
  have harg_pos : 0 < z.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hzim.le) (fun h ↦ ?_)
    have := Complex.arg_eq_zero_iff.mp h.symm
    linarith
  have harg_lt : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hzim.ne')
  set r : ℝ := Real.exp (Real.log ‖z‖ / 3)
  set θ : ℝ := z.arg / 3
  have hr : 0 < r := Real.exp_pos _
  have hθ0 : 0 < θ := div_pos harg_pos (by norm_num)
  have hθpi : θ < Real.pi / 3 := div_lt_div_of_pos_right harg_lt (by norm_num)
  have hu_eq : cardanoU P =
      ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [cardanoU_def, cardanoCbrt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hz0)]
    have hlog : Complex.log z / 3 = ((Real.log ‖z‖ / 3 : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re]
      · simp [Complex.log_im, θ]
    rw [hlog, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hu_re : (cardanoU P).re = r * Real.cos θ := by
    rw [hu_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hu_im : (cardanoU P).im = r * Real.sin θ := by
    rw [hu_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (lt_trans hθpi (by linarith [Real.pi_pos]))
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_trans hθpi (by linarith [Real.pi_pos])⟩
  have htan : Real.tan θ < Real.tan (Real.pi / 3) :=
    Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], lt_trans hθpi (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      hθpi
  rw [Real.tan_pi_div_three, Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos] at htan
  rw [hu_re, hu_im]
  exact ⟨mul_pos hr hsin, by nlinarith⟩

private lemma triple_eq_of_set_eq_of_lt {a b c x y z : ℝ}
    (hset : ({a, b, c} : Set ℝ) = {x, y, z})
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z) :
    a = x ∧ b = y ∧ c = z := by
  have hmem_a : a ∈ ({x, y, z} : Set ℝ) := by rw [← hset]; simp
  have hmem_b : b ∈ ({x, y, z} : Set ℝ) := by rw [← hset]; simp
  have hmem_c : c ∈ ({x, y, z} : Set ℝ) := by rw [← hset]; simp
  have hmem_x : x ∈ ({a, b, c} : Set ℝ) := by rw [hset]; simp
  have hmem_z : z ∈ ({a, b, c} : Set ℝ) := by rw [hset]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_a hmem_b hmem_c hmem_x hmem_z
  have hax : a = x := by
    rcases hmem_a with rfl | rfl | rfl
    · rfl
    · rcases hmem_x with h | h | h <;> linarith
    · rcases hmem_x with h | h | h <;> linarith
  have hcz : c = z := by
    rcases hmem_c with rfl | rfl | rfl
    · rcases hmem_z with h | h | h <;> linarith
    · rcases hmem_z with h | h | h <;> linarith
    · rfl
  have hby : b = y := by
    rcases hmem_b with rfl | rfl | rfl <;> linarith
  exact ⟨hax, hby, hcz⟩

/-- Exact identification of the three principal-branch Cardano root formulas
`cardanoRoot₂`, `cardanoRoot₃`, `cardanoRoot₁` with the ordered real roots
`realRoot1 < realRoot2 < realRoot3` for any real cubic with `P.a > 0` and `cardanoDelta P < 0`. -/
theorem cardanoRoot_eq_realRoots_of_cardanoDelta_neg {P : Cubic ℝ}
    (ha : 0 < P.a) (hΔ : cardanoDelta P < 0) :
    cardanoRoot₂ P = (P.realRoot1 : ℂ) ∧
    cardanoRoot₃ P = (P.realRoot2 : ℂ) ∧
    cardanoRoot₁ P = (P.realRoot3 : ℂ) := by
  have haC : (P.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hdisc : 0 < P.discr := by
    have hdiv := cardanoDelta_eq_neg_discr_div ha.ne'
    have hden : 0 < 108 * P.a ^ 4 := by positivity
    rw [hdiv] at hΔ
    rcases div_neg_iff.mp hΔ with ⟨_, hneg⟩ | ⟨hneg, _⟩
    · linarith
    · linarith
  have hΔ₀ : 0 < P.deltaZero := Cubic.deltaZero_pos_of_discr_pos ha.ne' hdisc
  have hr12 : P.realRoot1 < P.realRoot2 := Cubic.realRoot1_lt_realRoot2_of_discr_pos ha hdisc
  have hr23 : P.realRoot2 < P.realRoot3 := Cubic.realRoot2_lt_realRoot3_of_discr_pos ha hdisc
  have hu3 : cardanoU P ^ 3 = -(depressedQ P : ℂ) / 2 + cardanoSqrtDelta P := by
    rw [cardanoU_def, cardanoCbrt_pow_three]
  have hv3 : cardanoV P ^ 3 = -(depressedQ P : ℂ) / 2 - cardanoSqrtDelta P := by
    rw [cardanoV_def, cardanoCbrt_pow_three]
  have huv := cardanoUV_eq_of_cardanoDelta_neg hΔ
  obtain ⟨_, _, _, hfac⟩ := cardano_complex_roots ha.ne' hu3 hv3 huv
  change P.toPoly.map (algebraMap ℝ ℂ) =
    C (P.a : ℂ) * (X - C (cardanoRoot₁ P)) *
      (X - C (cardanoRoot₂ P)) * (X - C (cardanoRoot₃ P)) at hfac
  have hmem_of_eval : ∀ t : ℝ,
      P.toPoly.eval t = 0 →
        (t : ℂ) ∈ ({cardanoRoot₁ P, cardanoRoot₂ P, cardanoRoot₃ P} : Set ℂ) := by
    intro t ht
    have hev : (P.toPoly.map (algebraMap ℝ ℂ)).eval (t : ℂ) = 0 := by
      rw [Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_hom, ht, map_zero]
    rw [hfac] at hev
    simp only [eval_mul, eval_C, eval_sub, eval_X, mul_eq_zero, sub_eq_zero, haC, false_or,
      or_assoc] at hev
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hev
  have hmem1 := hmem_of_eval P.realRoot1 (Cubic.eval_toPoly_realRoot1 ha hdisc.le hΔ₀)
  have hmem2 := hmem_of_eval P.realRoot2 (Cubic.eval_toPoly_realRoot2 ha hdisc.le hΔ₀)
  have hmem3 := hmem_of_eval P.realRoot3 (Cubic.eval_toPoly_realRoot3 ha hdisc.le hΔ₀)
  have hne12 : (P.realRoot1 : ℂ) ≠ (P.realRoot2 : ℂ) :=
    fun h ↦ hr12.ne (Complex.ofReal_inj.mp h)
  have hne13 : (P.realRoot1 : ℂ) ≠ (P.realRoot3 : ℂ) :=
    fun h ↦ (hr12.trans hr23).ne (Complex.ofReal_inj.mp h)
  have hne23 : (P.realRoot2 : ℂ) ≠ (P.realRoot3 : ℂ) :=
    fun h ↦ hr23.ne (Complex.ofReal_inj.mp h)
  have hsetC : ({cardanoRoot₁ P, cardanoRoot₂ P, cardanoRoot₃ P} : Set ℂ) =
      {(P.realRoot1 : ℂ), (P.realRoot2 : ℂ), (P.realRoot3 : ℂ)} :=
    set_triple_eq_of_mem_of_ne hne12 hne13 hne23 hmem1 hmem2 hmem3
  have him_zero : ∀ z ∈ ({cardanoRoot₁ P, cardanoRoot₂ P, cardanoRoot₃ P} : Set ℂ),
      z = (z.re : ℂ) := by
    intro z hz
    rw [hsetC] at hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simp
  have hreal1 : cardanoRoot₁ P = ((cardanoRoot₁ P).re : ℂ) := him_zero _ (by simp)
  have hreal2 : cardanoRoot₂ P = ((cardanoRoot₂ P).re : ℂ) := him_zero _ (by simp)
  have hreal3 : cardanoRoot₃ P = ((cardanoRoot₃ P).re : ℂ) := him_zero _ (by simp)
  have hsetR : ({(cardanoRoot₂ P).re, (cardanoRoot₃ P).re, (cardanoRoot₁ P).re} : Set ℝ) =
      {P.realRoot1, P.realRoot2, P.realRoot3} := by
    ext x
    have hxC : (x : ℂ) ∈ ({cardanoRoot₁ P, cardanoRoot₂ P, cardanoRoot₃ P} : Set ℂ) ↔
        (x : ℂ) ∈ ({(P.realRoot1 : ℂ), (P.realRoot2 : ℂ), (P.realRoot3 : ℂ)} : Set ℂ) := by
      rw [hsetC]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxC ⊢
    constructor
    · rintro (rfl | rfl | rfl)
      · have h := hxC.mp (Or.inr (Or.inl hreal2.symm))
        exact h.imp Complex.ofReal_inj.mp (Or.imp Complex.ofReal_inj.mp Complex.ofReal_inj.mp)
      · have h := hxC.mp (Or.inr (Or.inr hreal3.symm))
        exact h.imp Complex.ofReal_inj.mp (Or.imp Complex.ofReal_inj.mp Complex.ofReal_inj.mp)
      · have h := hxC.mp (Or.inl hreal1.symm)
        exact h.imp Complex.ofReal_inj.mp (Or.imp Complex.ofReal_inj.mp Complex.ofReal_inj.mp)
    · rintro (rfl | rfl | rfl)
      · rcases hxC.mpr (Or.inl rfl) with h | h | h
        · exact Or.inr (Or.inr (congrArg Complex.re h))
        · exact Or.inl (congrArg Complex.re h)
        · exact Or.inr (Or.inl (congrArg Complex.re h))
      · rcases hxC.mpr (Or.inr (Or.inl rfl)) with h | h | h
        · exact Or.inr (Or.inr (congrArg Complex.re h))
        · exact Or.inl (congrArg Complex.re h)
        · exact Or.inr (Or.inl (congrArg Complex.re h))
      · rcases hxC.mpr (Or.inr (Or.inr rfl)) with h | h | h
        · exact Or.inr (Or.inr (congrArg Complex.re h))
        · exact Or.inl (congrArg Complex.re h)
        · exact Or.inr (Or.inl (congrArg Complex.re h))
  have hv_star : cardanoV P = star (cardanoU P) :=
    cardanoV_eq_star_cardanoU_of_cardanoDelta_neg hΔ
  obtain ⟨hu_im_pos, hu_im_lt⟩ := cardanoU_im_bounds hΔ
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hω_re : omegaC.re = -(1 / 2 : ℝ) := by rw [omegaC_def]; simp; norm_num
  have hω_im : omegaC.im = Real.sqrt 3 / 2 := by rw [omegaC_def]; simp
  have hω2_re : (omegaC ^ 2).re = -(1 / 2 : ℝ) := by
    rw [sq, Complex.mul_re, hω_re, hω_im]; nlinarith
  have hω2_im : (omegaC ^ 2).im = -(Real.sqrt 3 / 2) := by
    rw [sq, Complex.mul_im, hω_re, hω_im]; ring
  have hr1_re : (cardanoU P + cardanoV P).re = 2 * (cardanoU P).re := by
    rw [hv_star, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hr2_re : (omegaC * cardanoU P + omegaC ^ 2 * cardanoV P).re =
      -(cardanoU P).re - Real.sqrt 3 * (cardanoU P).im := by
    rw [hv_star, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, hω_re, hω_im, hω2_re, hω2_im]
    ring
  have hr3_re : (omegaC ^ 2 * cardanoU P + omegaC * cardanoV P).re =
      -(cardanoU P).re + Real.sqrt 3 * (cardanoU P).im := by
    rw [hv_star, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, hω_re, hω_im, hω2_re, hω2_im]
    ring
  have hlt23 : (cardanoRoot₂ P).re < (cardanoRoot₃ P).re := by
    rw [cardanoRoot₂_def, cardanoRoot₃_def, Complex.sub_re, Complex.sub_re, hr2_re, hr3_re]
    nlinarith [mul_pos hsqrt3_pos hu_im_pos]
  have hlt31 : (cardanoRoot₃ P).re < (cardanoRoot₁ P).re := by
    rw [cardanoRoot₃_def, cardanoRoot₁_def, Complex.sub_re, Complex.sub_re, hr3_re, hr1_re]
    have hdiff : 0 < Real.sqrt 3 * (Real.sqrt 3 * (cardanoU P).re - (cardanoU P).im) :=
      mul_pos hsqrt3_pos (sub_pos.mpr hu_im_lt)
    nlinarith [hsq3]
  obtain ⟨e1, e2, e3⟩ := triple_eq_of_set_eq_of_lt hsetR hlt23 hlt31 hr12 hr23
  refine ⟨?_, ?_, ?_⟩
  · rw [hreal2, e1]
  · rw [hreal3, e2]
  · rw [hreal1, e3]

/-- Exact closed-form identification for `betaCubic`: the three principal-branch Cardano root
formulas `cardanoRoot₂`, `cardanoRoot₃`, `cardanoRoot₁` coincide with `realRoot1`, `realRoot2`,
`realRoot3` respectively; in particular `cardanoRoot₁` is the unique positive real root. -/
theorem betaCubic_cardanoRoot_eq_realRoots {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    let P := betaCubic c d A E B α₀ α₁
    cardanoRoot₂ P = (P.realRoot1 : ℂ) ∧
    cardanoRoot₃ P = (P.realRoot2 : ℂ) ∧
    cardanoRoot₁ P = (P.realRoot3 : ℂ) :=
  cardanoRoot_eq_realRoots_of_cardanoDelta_neg
    (betaCubic_a_pos hBd hα₀ hα₁)
    (betaCubic_cardanoDelta_neg hc hBd hA hE hα₀ hα₁)

/-- Principal-branch Cardano characterization for `betaCubic`: the concrete formulas
`{cardanoRoot₁ P, cardanoRoot₂ P, cardanoRoot₃ P}` from `\eqref{posterior_beta}` equal
`{realRoot1, realRoot2, realRoot3}` embedded in `ℂ`, and `cardanoRoot₁ P` is the unique
positive real member (equal to `(P.realRoot3 : ℂ)`). -/
theorem betaCubic_principal_cardano_roots_eq_realRoots {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    let P := betaCubic c d A E B α₀ α₁
    ({cardanoRoot₁ P, cardanoRoot₂ P, cardanoRoot₃ P} : Set ℂ) =
      {(P.realRoot1 : ℂ), (P.realRoot2 : ℂ), (P.realRoot3 : ℂ)} ∧
    (∀ r ∈ ({cardanoRoot₁ P, cardanoRoot₂ P, cardanoRoot₃ P} : Set ℂ),
      (∃ t : ℝ, 0 < t ∧ r = (t : ℂ)) ↔ r = cardanoRoot₁ P) ∧
    cardanoRoot₁ P = (P.realRoot3 : ℂ) ∧
    0 < (cardanoRoot₁ P).re := by
  intro P
  obtain ⟨hr2, hr3, hr1⟩ :=
    betaCubic_cardanoRoot_eq_realRoots hc hBd hA hE hα₀ hα₁
  have h12 := betaCubic_realRoot1_lt_realRoot2_lt_zero hc hBd hA hE hα₀ hα₁
  have hr3pos := betaCubic_realRoot3_pos hc hBd hA hE hα₀ hα₁
  have hset : ({cardanoRoot₁ P, cardanoRoot₂ P, cardanoRoot₃ P} : Set ℂ) =
      {(P.realRoot1 : ℂ), (P.realRoot2 : ℂ), (P.realRoot3 : ℂ)} := by
    rw [hr1, hr2, hr3]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  refine ⟨hset, fun r hr ↦ ?_, hr1, ?_⟩
  · rw [hset] at hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    refine ⟨fun ⟨t, ht, hrt⟩ ↦ ?_, fun h ↦ ⟨P.realRoot3, hr3pos, h.trans hr1⟩⟩
    rcases hr with rfl | rfl | rfl
    · have h := Complex.ofReal_inj.mp hrt; linarith [h12.1, h12.2]
    · have h := Complex.ofReal_inj.mp hrt; linarith [h12.2]
    · exact hr1.symm
  · rw [hr1, Complex.ofReal_re]; exact hr3pos

/-! ### Part 6: Strict Upper Bound `0 < β_i < c / d` -/

/-- Exact algebraic expansion of `(betaCubic ...).toPoly.eval (c / d)`. -/
theorem eval_betaCubic_at_c_div_d (c d A E B α₀ α₁ : ℝ) (hd : d ≠ 0) :
    (betaCubic c d A E B α₀ α₁).toPoly.eval (c / d) =
      (1 / d ^ 3) * (2 * A * E * d ^ 3 +
        2 * ((B * E + α₀ / 2) * A + E * α₁ / 2) * c * d ^ 2 +
        2 * B * c ^ 2 * (A * α₀ + E * α₁) * d +
        2 * c ^ 3 * α₀ * α₁ * B) := by
  rw [Cubic.eval_toPoly, betaCubic_a, betaCubic_b, betaCubic_c, betaCubic_d]
  field_simp [hd]; ring

/-- Positivity of `betaCubic` at `c / d` under `c > 0`, `d > 0`, `B ≥ 0`, and positive
`A, E, α₀, α₁`. -/
theorem eval_betaCubic_at_c_div_d_pos {c d A E B α₀ α₁ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hB : 0 ≤ B)
    (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    0 < (betaCubic c d A E B α₀ α₁).toPoly.eval (c / d) := by
  rw [eval_betaCubic_at_c_div_d c d A E B α₀ α₁ hd.ne']
  have : 0 < 2 * A * E * d ^ 3 := by positivity
  have : 0 ≤ 2 * ((B * E + α₀ / 2) * A + E * α₁ / 2) * c * d ^ 2 := by positivity
  have : 0 ≤ 2 * B * c ^ 2 * (A * α₀ + E * α₁) * d := by positivity
  have : 0 ≤ 2 * c ^ 3 * α₀ * α₁ * B := by positivity
  have : 0 < 1 / d ^ 3 := by positivity
  nlinarith

/-- Sharper upper bound `t < c / (B + d)` for the unique positive root of `betaCubic`. -/
theorem betaCubic_unique_pos_root_lt_c_div_B_add_d {c d A E B α₀ α₁ t : ℝ}
    (hc : 1 < c) (hBd : 0 < B + d) (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (ht : 0 < t) (hroot : (betaCubic c d A E B α₀ α₁).toPoly.eval t = 0) :
    t < c / (B + d) := by
  have hcpos : 0 < c := by linarith
  have hcbd : 0 < c / (B + d) := div_pos hcpos hBd
  have hval : betaStationaryFun c d A E B α₀ α₁ (c / (B + d)) < 0 := by
    rw [betaStationaryFun_def]
    have h1 : (c - 1) / (c / (B + d)) - d - B = -((B + d) / c) := by
      field_simp [hBd.ne', hcpos.ne']; ring
    have h2 : α₁ / (A + (c / (B + d)) * α₁) < (B + d) / c := by
      rw [div_lt_div_iff₀ (by positivity) hcpos]
      have : (B + d) * (c / (B + d) * α₁) = c * α₁ := by field_simp [hBd.ne']
      nlinarith [mul_pos hBd hA]
    have h3 : α₀ / (E + (c / (B + d)) * α₀) < (B + d) / c := by
      rw [div_lt_div_iff₀ (by positivity) hcpos]
      have : (B + d) * (c / (B + d) * α₀) = c * α₀ := by field_simp [hBd.ne']
      nlinarith [mul_pos hBd hE]
    linarith
  have hft := (betaStationaryFun_eq_zero_iff_eval_betaCubic_eq_zero ht hA hE hα₀ hα₁).mpr hroot
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq] at hval; linarith
  · have := strictAntiOn_betaStationaryFun (d := d) (B := B) hc hA hE hα₀ hα₁ hcbd ht hlt
    linarith

/-- Scalar cubic root upper bound: the unique positive root `t` of `betaCubic` satisfies
`0 < t ∧ t < c / d`. -/
theorem betaCubic_unique_pos_root_lt_c_div_d {c d A E B α₀ α₁ t : ℝ}
    (hc : 1 < c) (hd : 0 < d) (hB : 0 ≤ B)
    (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (ht : 0 < t) (hroot : (betaCubic c d A E B α₀ α₁).toPoly.eval t = 0) :
    0 < t ∧ t < c / d := by
  have hlt1 := betaCubic_unique_pos_root_lt_c_div_B_add_d hc (by linarith) hA hE hα₀ hα₁ ht hroot
  have hle2 : c / (B + d) ≤ c / d := div_le_div_of_nonneg_left (by linarith) hd (by linarith)
  exact ⟨ht, lt_of_lt_of_le hlt1 hle2⟩

/-- Rational stationarity root upper bound: the unique positive root `t` of `betaStationaryFun`
satisfies `0 < t ∧ t < c / d`. -/
theorem betaStationaryFun_unique_pos_root_lt_c_div_d {c d A E B α₀ α₁ t : ℝ}
    (hc : 1 < c) (hd : 0 < d) (hB : 0 ≤ B)
    (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (ht : 0 < t) (hroot : betaStationaryFun c d A E B α₀ α₁ t = 0) :
    0 < t ∧ t < c / d :=
  betaCubic_unique_pos_root_lt_c_div_d hc hd hB hA hE hα₀ hα₁ ht
    ((betaStationaryFun_eq_zero_iff_eval_betaCubic_eq_zero ht hA hE hα₀ hα₁).mp hroot)

/-- `Cubic.realRoot3` upper bound: `0 < (betaCubic ...).realRoot3 < c / d`. -/
theorem betaCubic_realRoot3_mem_Ioo_zero_c_div_d {c d A E B α₀ α₁ : ℝ}
    (hc : 1 < c) (hd : 0 < d) (hB : 0 ≤ B)
    (hA : 0 < A) (hE : 0 < E) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    0 < (betaCubic c d A E B α₀ α₁).realRoot3 ∧
      (betaCubic c d A E B α₀ α₁).realRoot3 < c / d := by
  have hBd : 0 < B + d := by linarith
  have hrpos := betaCubic_realRoot3_pos hc hBd hA hE hα₀ hα₁
  have hroot := (betaCubic_realRoot3_is_unique_pos_root hc hBd hA hE hα₀ hα₁ hrpos).mpr rfl
  exact betaCubic_unique_pos_root_lt_c_div_d hc hd hB hA hE hα₀ hα₁ hrpos hroot

/-- Indexed model upper bound: for every `i : Fin (n - 1)`, the unique positive stationary point
`t` satisfies `0 < t ∧ t < c / d`. -/
theorem beta_update_mem_Ioo_zero_c_div_d {n : ℕ} (c d : ℝ) (s α : Fin n → ℝ)
    (β : Fin (n - 1) → ℝ) (i : Fin (n - 1))
    (hα : ∀ k, 0 < α k) (hβ : ∀ j, 0 ≤ β j) (hs : ∀ k, 0 ≤ s k)
    (hc : 1 < c) (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (hstat : betaStationaryFun c d (betaA α β i) (betaE α β i) (betaB α s i)
      (α ⟨i.val, by omega⟩) (α ⟨i.val + 1, by omega⟩) t = 0) :
    0 < t ∧ t < c / d :=
  betaStationaryFun_unique_pos_root_lt_c_div_d hc hd
    (betaB_nonneg (fun k ↦ (hα k).le) hs i)
    (betaA_pos hα hβ i) (betaE_pos hα hβ i) (hα _) (hα _) ht hstat

end Papers.arxiv_2505_08518
