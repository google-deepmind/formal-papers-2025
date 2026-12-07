module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2511_03708.ProblemSetup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Feasible Exponent Interval and Calculus of `h_M`

Defines the feasible `γ`-range `[gMin d β, gMax d β]`, the inverse map `alphaOfGamma`, the
geometric denominator polynomial `geomPoly M`, and the derivative `hFunDeriv M` of `hFun M`
(`Section 3.1` and `Appendix B` of `arXiv:2511.03708v2`). Proves strict negativity `h_M' < 0`,
strict positivity `1 + h_M' > 0`, strict monotonicity of `h_M'` (`h_M'' > 0`), strict antitonicity,
and strict convexity of `hFun M` on `(0, 1)`.

## Main declarations

- `Papers.arxiv_2511_03708.gMin`, `Papers.arxiv_2511_03708.gMax`,
  `Papers.arxiv_2511_03708.gammaInterval`, `Papers.arxiv_2511_03708.alphaOfGamma`
- `Papers.arxiv_2511_03708.geomPoly`, `Papers.arxiv_2511_03708.geomPolyDeriv`,
  `Papers.arxiv_2511_03708.geomPolyDeriv2`, `Papers.arxiv_2511_03708.hFunDeriv`
- `Papers.arxiv_2511_03708.hasDerivAt_hFun`, `Papers.arxiv_2511_03708.hFunDeriv_neg`,
  `Papers.arxiv_2511_03708.one_add_hFunDeriv_pos`,
  `Papers.arxiv_2511_03708.strictMono_hFunDeriv`, `Papers.arxiv_2511_03708.strictAnti_hFun`,
  `Papers.arxiv_2511_03708.strictConvexOn_hFun`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 3.1 and Section 3.5: feasible `γ`-range `[γ_min, γ_max]`.
- Appendix B: calculus, strict
  convexity, and `1 + h_M' > 0` properties of `h_M`.

## Formalization Notes

None.
-/

public section

open Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_03708

/-! ### Feasible `γ`-range and calculus of `h_M` -/

section GammaAndH

/-- Lower endpoint `γ_min = β / (2 β + d)` of the feasible exponent range. -/
noncomputable def gMin (d : ℕ) (β : ℝ) : ℝ := β / (2 * β + d)

/-- Upper endpoint `γ_max = (d + β) / (2 β + d)` of the feasible exponent range. -/
noncomputable def gMax (d : ℕ) (β : ℝ) : ℝ := (d + β) / (2 * β + d)

/-- Closed interval `S = [γ_min, γ_max]`. -/
noncomputable def gammaInterval (d : ℕ) (β : ℝ) : Set ℝ := Set.Icc (gMin d β) (gMax d β)

/-- Definitional formula for `gMin`. -/
theorem gMin_def (d : ℕ) (β : ℝ) : gMin d β = β / (2 * β + d) := by rfl

/-- Definitional formula for `gMax`. -/
theorem gMax_def (d : ℕ) (β : ℝ) : gMax d β = (d + β) / (2 * β + d) := by rfl

/-- Definitional formula for `gammaInterval`. -/
theorem gammaInterval_def (d : ℕ) (β : ℝ) :
    gammaInterval d β = Set.Icc (gMin d β) (gMax d β) := by rfl

/-- Strict positivity `0 < gMin d β` for `1 ≤ d` and `0 < β`. -/
theorem gMin_pos {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) : 0 < gMin d β := by
  rw [gMin_def]; have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity

/-- Upper bound `gMin d β < 1 / 2` for `1 ≤ d` and `0 < β`. -/
theorem gMin_lt_half {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) : gMin d β < 1 / 2 := by
  rw [gMin_def, div_lt_div_iff₀ (by have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity)
    (by norm_num)]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- Lower bound `2 / 3 ≤ gMax d β` for `1 ≤ d` and `0 < β ≤ 1`. -/
theorem two_thirds_le_gMax {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    2 / 3 ≤ gMax d β := by
  rw [gMax_def, div_le_div_iff₀ (by norm_num)
    (by have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity)]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- Upper bound `gMax d β < 1` for `1 ≤ d` and `0 < β`. -/
theorem gMax_lt_one {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) : gMax d β < 1 := by
  rw [gMax_def, div_lt_one (by have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity)]
  linarith

/-- Strict inequality `gMin d β < gMax d β` for `1 ≤ d` and `0 < β ≤ 1`. -/
theorem gMin_lt_gMax {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    gMin d β < gMax d β :=
  (gMin_lt_half hd hβ0).trans_le (le_trans (by norm_num) (two_thirds_le_gMax hd hβ0 hβ1))

/-- Range of `batchGamma d β` over `[0, d / β]` lies in `[gMin d β, gMax d β]`. -/
theorem batchGamma_mem_gammaInterval {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) {α : ℝ≥0∞}
    (hα : α ≤ ENNReal.ofReal ((d : ℝ) / β)) :
    batchGamma d β α ∈ gammaInterval d β := by
  rw [gammaInterval_def, gMin_def, gMax_def, batchGamma_def]
  have htop : α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hα
  have h0 : 0 ≤ α.toReal := ENNReal.toReal_nonneg
  have hle : α.toReal ≤ (d : ℝ) / β :=
    (ENNReal.toReal_le_toReal htop ENNReal.ofReal_ne_top).2 hα |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden : 0 < 2 * β + d := by positivity
  refine ⟨div_le_div_of_nonneg_right (by nlinarith) hden.le,
    div_le_div_of_nonneg_right ?_ hden.le⟩
  have hmul : β * α.toReal ≤ d := (le_div_iff₀' hβ0).1 hle
  linarith

/-- Inverse map from `γ ∈ [gMin, gMax]` back to `α ∈ [0, d/β]`. -/
noncomputable def alphaOfGamma (d : ℕ) (β g : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * β + d) * g / β - 1)

/-- Definitional formula for `alphaOfGamma`. -/
theorem alphaOfGamma_def (d : ℕ) (β g : ℝ) :
    alphaOfGamma d β g = ENNReal.ofReal ((2 * β + d) * g / β - 1) := by rfl

/-- `alphaOfGamma d β g` lies in `[0, d / β]` whenever `g ∈ gammaInterval d β`. -/
theorem alphaOfGamma_le {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) {g : ℝ}
    (hg : g ∈ gammaInterval d β) :
    alphaOfGamma d β g ≤ ENNReal.ofReal ((d : ℝ) / β) := by
  dsimp only [alphaOfGamma]
  rw [gammaInterval_def, gMin_def, gMax_def] at hg
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden : 0 < 2 * β + d := by positivity
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (2 * β + d) * g ≤ d + β := (le_div_iff₀' hden).mp hg.2
  have hdiv : (2 * β + d) * g / β - 1 ≤ (d : ℝ) / β := by
    rw [sub_le_iff_le_add, div_add_one hβ0.ne', div_le_div_iff₀ hβ0 hβ0]
    nlinarith
  exact hdiv

@[simp]
theorem batchGamma_alphaOfGamma {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ0 : 0 < β) {g : ℝ}
    (hg : g ∈ gammaInterval d β) :
    batchGamma d β (alphaOfGamma d β g) = g := by
  rw [alphaOfGamma_def, batchGamma_def]
  rw [gammaInterval_def, gMin_def, gMax_def] at hg
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden : 0 < 2 * β + d := by positivity
  have hge : 0 ≤ (2 * β + d) * g / β - 1 := by
    have h1 : β ≤ (2 * β + d) * g := (div_le_iff₀' hden).mp hg.1
    rw [sub_nonneg, le_div_iff₀ hβ0, one_mul]; exact h1
  rw [ENNReal.toReal_ofReal hge]
  field_simp [hβ0.ne', hden.ne']
  ring

/-- Polynomial denominator `p_M(g) = ∑_{k=0}^{M-1} g^k` (`hFun M g = (p_M g)⁻¹`). -/
def geomPoly (M : ℕ) (g : ℝ) : ℝ := ∑ k ∈ Finset.range M, g ^ k

/-- Derivative `p_M'(g) = ∑_{k=0}^{M-1} k g^{k-1}`. -/
def geomPolyDeriv (M : ℕ) (g : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, (k : ℝ) * g ^ (k - 1)

/-- Second derivative `p_M''(g) = ∑_{k=0}^{M-1} k (k - 1) g^{k-2}`. -/
def geomPolyDeriv2 (M : ℕ) (g : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, (k : ℝ) * ((k : ℝ) - 1) * g ^ (k - 2)

/-- Derivative `h_M'(g) = -p_M'(g) / p_M(g)²` on `(0, 1)`. -/
noncomputable def hFunDeriv (M : ℕ) (g : ℝ) : ℝ :=
  -geomPolyDeriv M g / (geomPoly M g) ^ 2

/-- Definitional formula for `geomPoly`. -/
theorem geomPoly_def (M : ℕ) (g : ℝ) : geomPoly M g = ∑ k ∈ Finset.range M, g ^ k := by rfl

/-- Definitional formula for `geomPolyDeriv`. -/
theorem geomPolyDeriv_def (M : ℕ) (g : ℝ) :
    geomPolyDeriv M g = ∑ k ∈ Finset.range M, (k : ℝ) * g ^ (k - 1) := by rfl

/-- Definitional formula for `geomPolyDeriv2`. -/
theorem geomPolyDeriv2_def (M : ℕ) (g : ℝ) :
    geomPolyDeriv2 M g = ∑ k ∈ Finset.range M, (k : ℝ) * ((k : ℝ) - 1) * g ^ (k - 2) := by rfl

/-- Definitional formula for `hFunDeriv`. -/
theorem hFunDeriv_def (M : ℕ) (g : ℝ) :
    hFunDeriv M g = -geomPolyDeriv M g / (geomPoly M g) ^ 2 := by rfl

/-- Lower bound `1 ≤ geomPoly M g` for `1 ≤ M` and `0 ≤ g`. -/
theorem geomPoly_pos {M : ℕ} (hM : 1 ≤ M) {g : ℝ} (hg : 0 ≤ g) :
    1 ≤ geomPoly M g := by
  rw [geomPoly_def]
  have h0 : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  calc (1 : ℝ) = g ^ 0 := (pow_zero g).symm
    _ ≤ ∑ k ∈ Finset.range M, g ^ k :=
        Finset.single_le_sum (fun k _ ↦ pow_nonneg hg k) h0

/-- For `g ≠ 1`, `hFun M g = (geomPoly M g)⁻¹`. -/
theorem hFun_eq_inv_geomPoly {M : ℕ} {g : ℝ} (hg : g ≠ 1) :
    hFun M g = (geomPoly M g)⁻¹ :=
  hFun_eq_inv_geomSum hg

/-- `HasDerivAt` for `geomPoly M`. -/
theorem hasDerivAt_geomPoly (M : ℕ) (g : ℝ) :
    HasDerivAt (geomPoly M) (geomPolyDeriv M g) g := by
  have hsum : geomPoly M = fun x ↦ ∑ k ∈ Finset.range M, x ^ k := rfl
  rw [hsum]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  simpa [mul_comm] using (hasDerivAt_pow k g)

/-- `HasDerivAt` for `geomPolyDeriv M`. -/
theorem hasDerivAt_geomPolyDeriv (M : ℕ) (g : ℝ) :
    HasDerivAt (geomPolyDeriv M) (geomPolyDeriv2 M g) g := by
  have hsum : geomPolyDeriv M = fun x ↦ ∑ k ∈ Finset.range M, (k : ℝ) * x ^ (k - 1) := rfl
  rw [hsum]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  rcases k with _ | k
  · simpa using hasDerivAt_const g (0 : ℝ)
  · simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_assoc] using
      ((hasDerivAt_pow k g).const_mul ((k : ℝ) + 1))

/-- `HasDerivAt` for `hFun M` on `[0, 1)`. -/
theorem hasDerivAt_hFun {M : ℕ} (hM : 1 ≤ M) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    HasDerivAt (hFun M) (hFunDeriv M g) g := by
  have hinv : HasDerivAt (fun x ↦ (geomPoly M x)⁻¹) (hFunDeriv M g) g :=
    (hasDerivAt_geomPoly M g).fun_inv (by linarith [geomPoly_pos hM hg0])
  have heq : hFun M =ᶠ[nhds g] fun x ↦ (geomPoly M x)⁻¹ := by
    filter_upwards [eventually_lt_nhds hg1] with x hx
    exact hFun_eq_inv_geomPoly hx.ne
  exact hinv.congr_of_eventuallyEq heq

/-- Strict negativity `hFunDeriv M g < 0` on `(0, 1)` for `2 ≤ M`. -/
theorem hFunDeriv_neg {M : ℕ} (hM : 2 ≤ M) {g : ℝ} (hg0 : 0 < g) (_hg1 : g < 1) :
    hFunDeriv M g < 0 := by
  rw [hFunDeriv_def, neg_div, neg_lt_zero]
  have hp : 0 < geomPoly M g := by linarith [geomPoly_pos (by omega : 1 ≤ M) hg0.le]
  have hd : 0 < geomPolyDeriv M g := by
    rw [geomPolyDeriv_def]
    have h1 : (1 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    calc (0 : ℝ) < (1 : ℕ) * g ^ (1 - 1) := by norm_num
      _ ≤ ∑ k ∈ Finset.range M, (k : ℝ) * g ^ (k - 1) :=
          Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) * g ^ (k - 1))
            (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hg0.le _)) h1
  exact div_pos hd (sq_pos_of_pos hp)

/-- Strict positivity `0 < 1 + hFunDeriv M g` for `g ∈ (0, 1)` and `2 ≤ M`
(used in `Lemma 17`, `main.tex:2916–2925`). -/
theorem one_add_hFunDeriv_pos {M : ℕ} (hM : 2 ≤ M) {g : ℝ} (hg0 : 0 < g) (_hg1 : g < 1) :
    0 < 1 + hFunDeriv M g := by
  have hp : 0 < geomPoly M g := by linarith [geomPoly_pos (by omega : 1 ≤ M) hg0.le]
  rw [hFunDeriv_def, add_div' _ _ _ (pow_ne_zero 2 hp.ne'), one_mul, ← sub_eq_add_neg, div_pos_iff]
  left
  refine ⟨?_, sq_pos_of_pos hp⟩
  have hid : (geomPoly M g) ^ 2 - geomPolyDeriv M g =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, g ^ (i + j) -
        ∑ k ∈ Finset.range M, (k : ℝ) * g ^ (k - 1) := by
    rw [geomPoly_def, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← pow_add]
    rfl
  have hreidx : ∑ k ∈ Finset.range M, (k : ℝ) * g ^ (k - 1) =
      ∑ k ∈ Finset.range (M - 1), ((k : ℝ) + 1) * g ^ k := by
    rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
    simp
  rw [hid, hreidx]
  have hsplit : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, g ^ (i + j) =
      ∑ k ∈ Finset.range (M - 1), ((k : ℝ) + 1) * g ^ k +
        ∑ s ∈ Finset.Ico (M - 1) (2 * M - 1),
          ((Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
            (Finset.range M ×ˢ Finset.range M)).card : ℝ) * g ^ s := by
    have hprod : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, g ^ (i + j) =
        ∑ s ∈ Finset.range (2 * M - 1),
          ((Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
            (Finset.range M ×ˢ Finset.range M)).card : ℝ) * g ^ s := by
      rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * M - 1))
        (g := fun p : ℕ × ℕ ↦ p.1 + p.2) (fun p hp ↦ by
          simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hprod, ← Finset.sum_range_add_sum_Ico _ (by omega : M - 1 ≤ 2 * M - 1)]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k < M - 1 := Finset.mem_range.mp hk
    have hbij : (Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = k)
        (Finset.range M ×ˢ Finset.range M)).card = k + 1 := by
      refine (Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega))
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          ext
          · exact h
          · have := (Finset.mem_filter.mp hp₁).2
            have := (Finset.mem_filter.mp hp₂).2
            omega)
        (fun a ha ↦ by
          have ha' : a < k + 1 := Finset.mem_range.mp ha
          exact ⟨(a, k - a), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩)).trans (Finset.card_range _)
    rw [hbij]; push_cast; ring
  rw [hsplit, add_sub_cancel_left]
  refine Finset.sum_pos' (fun s _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hg0.le _))
    ⟨M - 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
  have hne : (Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = M - 1)
      (Finset.range M ×ˢ Finset.range M)).Nonempty :=
    ⟨(0, M - 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩⟩
  exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)) (pow_pos hg0 _)

/-- Second-derivative numerator positivity `2 (p')^2 - p p'' > 0` for `g > 0`, `2 ≤ M`. -/
theorem two_sq_geomPolyDeriv_sub_mul_pos {M : ℕ} (hM : 2 ≤ M) {g : ℝ} (hg0 : 0 < g) :
    0 < 2 * (geomPolyDeriv M g) ^ 2 - geomPoly M g * geomPolyDeriv2 M g := by
  suffices 0 < g ^ 2 * (2 * (geomPolyDeriv M g) ^ 2 - geomPoly M g * geomPolyDeriv2 M g) from
    pos_of_mul_pos_right this (sq_nonneg g)
  have hleft : g ^ 2 * (geomPolyDeriv M g) ^ 2 =
      ∑ s ∈ Finset.range (2 * M - 1),
        (∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
          (Finset.range M ×ˢ Finset.range M), (p.1 : ℝ) * (p.2 : ℝ)) * g ^ s := by
    have hg1 : g * geomPolyDeriv M g = ∑ i ∈ Finset.range M, (i : ℝ) * g ^ i := by
      rw [geomPolyDeriv_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases i with _ | i
      · simp
      · rw [Nat.add_sub_cancel, pow_succ']; ring
    rw [show g ^ 2 * (geomPolyDeriv M g) ^ 2 = (g * geomPolyDeriv M g) ^ 2 by ring,
      hg1, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hterm : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        (i : ℝ) * g ^ i * ((j : ℝ) * g ^ j) =
        ∑ p ∈ Finset.range M ×ˢ Finset.range M, ((p.1 : ℝ) * (p.2 : ℝ)) * g ^ (p.1 + p.2) := by
      calc ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
              (i : ℝ) * g ^ i * ((j : ℝ) * g ^ j)
          = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ((i : ℝ) * (j : ℝ)) * g ^ (i + j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                rw [pow_add]; ring
        _ = ∑ p ∈ Finset.range M ×ˢ Finset.range M,
              ((p.1 : ℝ) * (p.2 : ℝ)) * g ^ (p.1 + p.2) := by
              rw [← Finset.sum_product']
    rw [hterm, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * M - 1))
      (g := fun p : ℕ × ℕ ↦ p.1 + p.2) (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  have hright : g ^ 2 * (geomPoly M g * geomPolyDeriv2 M g) =
      ∑ s ∈ Finset.range (2 * M - 1),
        (∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
          (Finset.range M ×ˢ Finset.range M), (p.2 : ℝ) * ((p.2 : ℝ) - 1)) * g ^ s := by
    have hg2 : g ^ 2 * geomPolyDeriv2 M g =
        ∑ j ∈ Finset.range M, (j : ℝ) * ((j : ℝ) - 1) * g ^ j := by
      rw [geomPolyDeriv2_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases j with _ | _ | j
      · simp
      · simp
      · rw [show j + 1 + 1 - 2 = j by omega, show (j + 1 + 1 : ℕ) = j + 2 by omega, pow_add]
        ring
    rw [show g ^ 2 * (geomPoly M g * geomPolyDeriv2 M g) =
        geomPoly M g * (g ^ 2 * geomPolyDeriv2 M g) by ring, geomPoly_def, hg2, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hterm : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        g ^ i * ((j : ℝ) * ((j : ℝ) - 1) * g ^ j) =
        ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          ((p.2 : ℝ) * ((p.2 : ℝ) - 1)) * g ^ (p.1 + p.2) := by
      calc ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
              g ^ i * ((j : ℝ) * ((j : ℝ) - 1) * g ^ j)
          = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
              ((j : ℝ) * ((j : ℝ) - 1)) * g ^ (i + j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                rw [pow_add]; ring
        _ = ∑ p ∈ Finset.range M ×ˢ Finset.range M,
              ((p.2 : ℝ) * ((p.2 : ℝ) - 1)) * g ^ (p.1 + p.2) := by
              rw [← Finset.sum_product']
    rw [hterm, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * M - 1))
      (g := fun p : ℕ × ℕ ↦ p.1 + p.2) (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [mul_sub, mul_left_comm (g ^ 2) 2, hleft, hright, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [← mul_assoc, ← sub_mul]
  have hcoeff_nonneg (s : ℕ) (hs : s ∈ Finset.range (2 * M - 1)) :
      0 ≤ (2 * ∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
          (Finset.range M ×ˢ Finset.range M), (p.1 : ℝ) * (p.2 : ℝ) -
        ∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
          (Finset.range M ×ˢ Finset.range M), (p.2 : ℝ) * ((p.2 : ℝ) - 1)) * g ^ s := by
    refine mul_nonneg ?_ (pow_nonneg hg0.le s)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hbij : ∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = s)
          (Finset.range M ×ˢ Finset.range M),
          (2 * ((p.1 : ℝ) * (p.2 : ℝ)) - (p.2 : ℝ) * ((p.2 : ℝ) - 1)) =
        ∑ j ∈ Finset.Ico (s + 1 - M) (min s (M - 1) + 1),
          (2 * ((s : ℝ) - j) * j - j * (j - 1)) := by
      refine Finset.sum_bij (fun p _ ↦ p.2)
        (fun p hp ↦ Finset.mem_Ico.mpr (by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          omega))
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          ext
          · have := (Finset.mem_filter.mp hp₁).2
            have := (Finset.mem_filter.mp hp₂).2
            omega
          · exact h)
        (fun j hj ↦ ⟨(s - j, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
            Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)⟩,
          by have := Finset.mem_Ico.mp hj; omega⟩, rfl⟩)
        (fun p hp ↦ by
          have hp_eq := (Finset.mem_filter.mp hp).2
          have : (p.1 : ℝ) = (s : ℝ) - (p.2 : ℝ) := by
            have hcast : ((p.1 + p.2 : ℕ) : ℝ) = (s : ℝ) := congrArg Nat.cast hp_eq
            push_cast at hcast; linarith
          rw [this, mul_assoc])
    rw [hbij]
    have hpoly (n : ℕ) : ∑ j ∈ Finset.range (n + 1),
        (2 * ((s : ℝ) - j) * j - j * (j - 1)) =
        (n : ℝ) * ((n : ℝ) + 1) * ((s : ℝ) - (n : ℝ)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    by_cases hsM : s ≤ M - 1
    · rw [show s + 1 - M = 0 by omega, min_eq_left hsM, Nat.Ico_zero_eq_range, hpoly s]
      simp
    · have hb : min s (M - 1) + 1 = M := by omega
      have hs_lt : s < 2 * M - 1 := Finset.mem_range.mp hs
      have hM_range : Finset.range M = Finset.range ((M - 1) + 1) :=
        congrArg Finset.range (by omega)
      rw [hb, Finset.sum_Ico_eq_sub _ (by omega : s + 1 - M ≤ M), hM_range, hpoly (M - 1)]
      have hsub_eq : s + 1 - M = (s - M) + 1 := by omega
      rw [hsub_eq, hpoly (s - M)]
      have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hsM_cast : ((s - M : ℕ) : ℝ) = (s : ℝ) - M := by rw [Nat.cast_sub (by omega)]
      rw [hM1, hsM_cast]
      have hfact : ((M : ℝ) - 1) * ((M : ℝ) - 1 + 1) * ((s : ℝ) - ((M : ℝ) - 1)) -
          ((s : ℝ) - M) * ((s : ℝ) - M + 1) * ((s : ℝ) - ((s : ℝ) - M)) =
          ((s : ℝ) + 1 - M) * (2 * (M : ℝ) - 1 - (s : ℝ)) * M := by ring
      rw [hfact]
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hs1 : (M : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show M ≤ s by omega)
      have hs2_nat : s + 2 ≤ 2 * M := by omega
      have hs2_cast : ((s + 2 : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast hs2_nat
      push_cast at hs2_cast
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hM_pos.le
  refine Finset.sum_pos' (fun s hs ↦ hcoeff_nonneg s hs) ⟨M, Finset.mem_range.mpr (by omega), ?_⟩
  have hpos_M : (2 * ∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = M)
      (Finset.range M ×ˢ Finset.range M), (p.1 : ℝ) * (p.2 : ℝ) -
    ∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = M)
      (Finset.range M ×ˢ Finset.range M), (p.2 : ℝ) * ((p.2 : ℝ) - 1)) =
    (M - 1 : ℝ) * M := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hbij : ∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 + p.2 = M)
          (Finset.range M ×ˢ Finset.range M),
          (2 * ((p.1 : ℝ) * (p.2 : ℝ)) - (p.2 : ℝ) * ((p.2 : ℝ) - 1)) =
        ∑ j ∈ Finset.Ico 1 M,
          (2 * ((M : ℝ) - j) * j - j * (j - 1)) := by
      refine Finset.sum_bij (fun p _ ↦ p.2)
        (fun p hp ↦ Finset.mem_Ico.mpr (by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          omega))
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          ext
          · have := (Finset.mem_filter.mp hp₁).2
            have := (Finset.mem_filter.mp hp₂).2
            omega
          · exact h)
        (fun j hj ↦ ⟨(M - j, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
            Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)⟩,
          by have := Finset.mem_Ico.mp hj; omega⟩, rfl⟩)
        (fun p hp ↦ by
          have hcast : ((p.1 + p.2 : ℕ) : ℝ) = (M : ℝ) :=
            congrArg Nat.cast (Finset.mem_filter.mp hp).2
          push_cast at hcast
          rw [show (p.1 : ℝ) = (M : ℝ) - (p.2 : ℝ) by linarith, mul_assoc])
    rw [hbij]
    have hpoly (n : ℕ) : ∑ j ∈ Finset.range (n + 1),
        (2 * ((M : ℝ) - j) * j - j * (j - 1)) =
        (n : ℝ) * ((n : ℝ) + 1) * ((M : ℝ) - (n : ℝ)) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hM_range : Finset.range M = Finset.range ((M - 1) + 1) :=
      congrArg Finset.range (by omega)
    rw [Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ M), hM_range, hpoly (M - 1)]
    have h1 : ∑ j ∈ Finset.range 1, (2 * ((M : ℝ) - j) * j - j * (j - 1)) = 0 := by simp
    rw [h1, sub_zero, Nat.cast_sub (by omega)]
    ring
  rw [hpos_M]
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  exact mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos hg0 M)

/-- `hFunDeriv M` is strictly increasing on `(0, 1)` for `2 ≤ M` (`h_M'' > 0`). -/
theorem strictMono_hFunDeriv {M : ℕ} (hM : 2 ≤ M) :
    StrictMonoOn (hFunDeriv M) (Set.Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · have hc1 : Continuous (geomPoly M) :=
      continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_geomPoly M x).continuousAt
    have hc2 : Continuous (geomPolyDeriv M) :=
      continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_geomPolyDeriv M x).continuousAt
    rw [show hFunDeriv M = fun x ↦ -geomPolyDeriv M x / (geomPoly M x) ^ 2 from rfl]
    refine ContinuousOn.div hc2.neg.continuousOn (hc1.pow 2).continuousOn fun x hx ↦ ?_
    exact pow_ne_zero 2 (by linarith [geomPoly_pos (by omega : 1 ≤ M) hx.1.le])
  · intro x hx
    rw [interior_Ioo] at hx
    have hderiv : HasDerivAt (hFunDeriv M)
        ((2 * (geomPolyDeriv M x) ^ 2 - geomPoly M x * geomPolyDeriv2 M x) /
          (geomPoly M x) ^ 3) x := by
      have hp_ne : geomPoly M x ≠ 0 := by linarith [geomPoly_pos (by omega : 1 ≤ M) hx.1.le]
      have hq : HasDerivAt (fun t ↦ (geomPoly M t) ^ 2)
          (2 * geomPoly M x * geomPolyDeriv M x) x := by
        simpa [mul_comm, mul_assoc] using (hasDerivAt_geomPoly M x).fun_pow 2
      have hnum : HasDerivAt (fun t ↦ -geomPolyDeriv M t) (-geomPolyDeriv2 M x) x :=
        (hasDerivAt_geomPolyDeriv M x).fun_neg
      have hdiv := hnum.fun_div hq (pow_ne_zero 2 hp_ne)
      rw [show hFunDeriv M = fun t ↦ -geomPolyDeriv M t / (geomPoly M t) ^ 2 from rfl]
      convert hdiv using 1
      field_simp [hp_ne]
      ring
    rw [hderiv.deriv]
    exact div_pos (two_sq_geomPolyDeriv_sub_mul_pos hM hx.1)
      (pow_pos (by linarith [geomPoly_pos (by omega : 1 ≤ M) hx.1.le]) 3)

/-- `hFun M` is strictly antitone on `(0, 1)` for `2 ≤ M`. -/
theorem strictAnti_hFun {M : ℕ} (hM : 2 ≤ M) :
    StrictAntiOn (hFun M) (Set.Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · rw [show hFun M = fun x ↦ (1 - x) / (1 - x ^ M) from funext (hFun_def M)]
    refine ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
      (continuous_const.sub (continuous_id.pow M)).continuousOn fun x hx ↦ ?_
    exact sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hx.1.le hx.2 (by omega)))
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_hFun (by omega : 1 ≤ M) hx.1.le hx.2).deriv]
    exact hFunDeriv_neg hM hx.1 hx.2

/-- `hFun M` is strictly convex on `(0, 1)` for `2 ≤ M`. -/
theorem strictConvexOn_hFun {M : ℕ} (hM : 2 ≤ M) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (hFun M) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1) ?_ ?_
  · rw [show hFun M = fun x ↦ (1 - x) / (1 - x ^ M) from funext (hFun_def M)]
    refine ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
      (continuous_const.sub (continuous_id.pow M)).continuousOn fun x hx ↦ ?_
    exact sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hx.1.le hx.2 (by omega)))
  · rw [interior_Ioo]
    refine (strictMono_hFunDeriv hM).congr fun x hx ↦ ?_
    exact (hasDerivAt_hFun (by omega : 1 ≤ M) hx.1.le hx.2).deriv.symm

end GammaAndH

end Papers.arxiv_2511_03708
