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

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2511_03708.LowerBound.StripeGeometry

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Multi-Stripe Hard-Instance Family, Smoothness, Margin, and Subcritical Regime

Constructs `bumpPhi`, `bumpConst`, `cellBump`, and the two-armed Bernoulli contextual bandit
family `hardBandit` over any `StripeLayout`; proves global `(β, L)`-Hölder smoothness
(`isHolderSmooth_hardBandit`), exact margin-set mass (`hardCovariateLaw_real_marginSet`), and
Tsybakov margin membership (`prop_smooth_margin_equalStripe`, `prop_smooth_margin`,
`hardBandit_mem_envClass_oracle`); establishes `propo_alpha_le` and `propo_alpha` (Proposition 1);
and proves two discrepancy counterexamples (`arXiv:2511.03708v2`).

## Main declarations

- `Papers.arxiv_2511_03708.bumpPhi`, `Papers.arxiv_2511_03708.bumpConst`
- `Papers.arxiv_2511_03708.StripeLayout.{stripeDelta, cellBump, hardPosReward, hardBandit}`
- `Papers.arxiv_2511_03708.StripeLayout.{isHolderSmooth_hardBandit, hardBandit_mem_envClass}`
- `Papers.arxiv_2511_03708.{prop_smooth_margin_equalStripe, prop_smooth_margin}`,
  `Papers.arxiv_2511_03708.hardBandit_mem_envClass_oracle`
- `Papers.arxiv_2511_03708.{propo_alpha_le, propo_alpha}`
- `Papers.arxiv_2511_03708.{exists_unrepaired_bumpConst_not_holder,
  exists_equalStripe_level_one_not_hasMargin}`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):
- Section 2.1, Section 5.2, Appendix A.4, and Appendix C.1.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_03708

/-! ### Bump function, reward family, and `(β, L)`-Hölder smoothness -/

section BumpAndReward

/-- Piecewise-linear radial bump `φ(r)`, extended by `1` on `(-∞, 0)`. -/
noncomputable def bumpPhi (r : ℝ) : ℝ :=
  if r < 0 then 1 else if r < 1 / 4 then 1 else if r < 1 / 2 then 2 - 4 * r else 0

theorem bumpPhi_def (r : ℝ) : bumpPhi r =
    if r < 0 then 1 else if r < 1 / 4 then 1 else if r < 1 / 2 then 2 - 4 * r else 0 := by rfl

@[simp, grind =]
theorem bumpPhi_of_lt_zero {r : ℝ} (hr : r < 0) : bumpPhi r = 1 := by
  rw [bumpPhi_def, ite_eq_left_iff.mpr fun h ↦ (h hr).elim]

@[grind =]
theorem bumpPhi_of_lt_quarter {r : ℝ} (hr : r < 1 / 4) : bumpPhi r = 1 := by
  rw [bumpPhi_def]; split_ifs <;> linarith

@[grind =]
theorem bumpPhi_of_ge_half {r : ℝ} (hr : 1 / 2 ≤ r) : bumpPhi r = 0 := by
  rw [bumpPhi_def]; split_ifs <;> linarith

theorem bumpPhi_eq_one_of_le_quarter {r : ℝ} (hr : r ≤ 1 / 4) : bumpPhi r = 1 := by
  rcases lt_or_eq_of_le hr with hlt | rfl
  · exact bumpPhi_of_lt_quarter hlt
  · rw [bumpPhi_def]; norm_num

theorem bumpPhi_mem_Icc (r : ℝ) : bumpPhi r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bumpPhi_def]; split_ifs <;> constructor <;> linarith

private theorem bumpPhi_eq_clamp (r : ℝ) : bumpPhi r = min 1 (max 0 (2 - 4 * r)) := by
  rw [bumpPhi_def, min_def, max_def]; split_ifs <;> linarith

theorem continuous_bumpPhi : Continuous bumpPhi := by rw [funext bumpPhi_eq_clamp]; fun_prop

theorem abs_bumpPhi_sub_le (a b : ℝ) : |bumpPhi a - bumpPhi b| ≤ 4 * |a - b| := by
  rw [bumpPhi_eq_clamp a, bumpPhi_eq_clamp b]
  have h1 (u v : ℝ) : |min 1 u - min 1 v| ≤ |u - v| := by
    rw [min_def, min_def]; split_ifs <;> exact abs_le.2
      ⟨by linarith [le_abs_self (u - v), neg_le_abs (u - v)],
       by linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
  have h0 (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
    rw [max_def, max_def]; split_ifs <;> exact abs_le.2
      ⟨by linarith [le_abs_self (u - v), neg_le_abs (u - v)],
       by linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
  refine (h1 _ _).trans ((h0 _ _).trans_eq ?_)
  rw [show (2 - 4 * a) - (2 - 4 * b) = -(4 * (a - b)) by ring, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]

theorem abs_bumpPhi_rpow_sub_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (a b : ℝ) :
    |bumpPhi a ^ β - bumpPhi b ^ β| ≤ (4 : ℝ) ^ β * |a - b| ^ β := by
  have hrpow {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : |u ^ β - v ^ β| ≤ |u - v| ^ β := by
    have h1 := Real.rpow_add_le_add_rpow hu (sub_nonneg.mpr huv) hβ0.le hβ1
    rw [add_sub_cancel] at h1
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hu huv hβ0.le)),
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]; linarith
  have hstep : |bumpPhi a ^ β - bumpPhi b ^ β| ≤ |bumpPhi a - bumpPhi b| ^ β := by
    rcases le_total (bumpPhi a) (bumpPhi b) with hab | hba
    · exact hrpow (bumpPhi_mem_Icc a).1 hab
    · rw [abs_sub_comm, abs_sub_comm (bumpPhi a)]; exact hrpow (bumpPhi_mem_Icc b).1 hba
  exact hstep.trans ((Real.rpow_le_rpow (abs_nonneg _) (abs_bumpPhi_sub_le a b) hβ0.le).trans_eq
    (Real.mul_rpow (by norm_num) (abs_nonneg _)))

/-- Repaired bump amplitude constant `D_φ = min (4^{-β} L / 2, 1 / 4)`. -/
noncomputable def bumpConst (β L : ℝ) : ℝ := min ((4 : ℝ) ^ (-β) * L / 2) (1 / 4)

theorem bumpConst_def (β L : ℝ) :
    bumpConst β L = min ((4 : ℝ) ^ (-β) * L / 2) (1 / 4) := by rfl

theorem bumpConst_pos (β : ℝ) {L : ℝ} (hL : 0 < L) : 0 < bumpConst β L := by
  rw [bumpConst_def]; exact lt_min (by positivity) (by norm_num)

theorem bumpConst_le_quarter (β L : ℝ) : bumpConst β L ≤ 1 / 4 := min_le_right _ _

theorem two_mul_four_rpow_mul_bumpConst_le (β L : ℝ) : 2 * (4 : ℝ) ^ β * bumpConst β L ≤ L := by
  have hpow : (4 : ℝ) ^ β * (4 : ℝ) ^ (-β) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq ?_
  calc 2 * (4 : ℝ) ^ β * ((4 : ℝ) ^ (-β) * L / 2) = (4 : ℝ) ^ β * (4 : ℝ) ^ (-β) * L := by ring
    _ = L := by rw [hpow, one_mul]

namespace StripeLayout

variable {d M : ℕ} (S_lay : StripeLayout d M)

/-- Per-stripe bump height `δ_m = D_φ * w_m ^ β`. -/
noncomputable def stripeDelta (β L_lip : ℝ) (m : Fin M) : ℝ :=
  bumpConst β L_lip * S_lay.cellWidth m ^ β

theorem stripeDelta_def (β L_lip : ℝ) (m : Fin M) :
    S_lay.stripeDelta β L_lip m = bumpConst β L_lip * S_lay.cellWidth m ^ β := by rfl

theorem stripeDelta_pos (β : ℝ) {L_lip : ℝ} (hL : 0 < L_lip) (m : Fin M) :
    0 < S_lay.stripeDelta β L_lip m :=
  mul_pos (bumpConst_pos β hL) (Real.rpow_pos_of_pos (S_lay.cellWidth_pos m) _)

theorem stripeDelta_le_quarter {β : ℝ} (hβ0 : 0 ≤ β) (L_lip : ℝ) (m : Fin M) :
    S_lay.stripeDelta β L_lip m ≤ 1 / 4 := by
  rw [stripeDelta_def]
  exact (mul_le_mul (bumpConst_le_quarter β L_lip) (Real.rpow_le_one (S_lay.cellWidth_pos m).le
    (S_lay.cellWidth_le_one m) hβ0) (Real.rpow_nonneg (S_lay.cellWidth_pos m).le _)
    (by norm_num)).trans_eq (mul_one _)

/-- Localized micro-cell bump `ξ_{m,j}(x) = δ_m * φ(w_m⁻¹ * ‖x - q_{m,j}‖)^β`. -/
noncomputable def cellBump (β L_lip : ℝ) (m : Fin M) (j : Fin (S_lay.numCells m))
    (x : Fin d → ℝ) : ℝ :=
  S_lay.stripeDelta β L_lip m *
    bumpPhi ((S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖) ^ β

theorem cellBump_def (β L_lip : ℝ) (m : Fin M) (j : Fin (S_lay.numCells m)) (x : Fin d → ℝ) :
    S_lay.cellBump β L_lip m j x = S_lay.stripeDelta β L_lip m *
      bumpPhi ((S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖) ^ β := by rfl

theorem cellBump_eq_zero_of_ge {β : ℝ} (hβ0 : 0 < β) (L_lip : ℝ) (m : Fin M)
    (j : Fin (S_lay.numCells m)) {x : Fin d → ℝ}
    (hx : S_lay.cellWidth m / 2 ≤ ‖x - S_lay.microCenter m j‖) :
    S_lay.cellBump β L_lip m j x = 0 := by
  rw [cellBump_def]; have hw := S_lay.cellWidth_pos m
  have hge : 1 / 2 ≤ (S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖ := by
    calc (1 / 2 : ℝ) = (S_lay.cellWidth m)⁻¹ * (S_lay.cellWidth m / 2) := by field_simp [hw.ne']
      _ ≤ _ := by gcongr
  rw [bumpPhi_of_ge_half hge, Real.zero_rpow hβ0.ne', mul_zero]

theorem cellBump_eq_zero_of_notMem {β : ℝ} (hβ0 : 0 < β) (L_lip : ℝ) (m : Fin M)
    (j : Fin (S_lay.numCells m)) {x : Fin d → ℝ} (hx : x ∉ S_lay.microCell m j) :
    S_lay.cellBump β L_lip m j x = 0 := by
  refine S_lay.cellBump_eq_zero_of_ge hβ0 L_lip m j ?_; by_contra hlt; push Not at hlt
  refine hx ((S_lay.mem_microCell_iff m j x).2 fun c ↦ ?_)
  have hc := abs_lt.1 (lt_of_le_of_lt
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - S_lay.microCenter m j) c) hlt)
  exact ⟨by linarith, by linarith⟩

theorem bumpPhi_eq_one_of_le_quarter {r : ℝ} (hr : r ≤ 1 / 4) : bumpPhi r = 1 :=
  Papers.arxiv_2511_03708.bumpPhi_eq_one_of_le_quarter hr

theorem cellBump_eq_stripeDelta_of_mem_microBall (β L_lip : ℝ) (m : Fin M)
    (j : Fin (S_lay.numCells m)) {x : Fin d → ℝ} (hx : x ∈ S_lay.microBall m j) :
    S_lay.cellBump β L_lip m j x = S_lay.stripeDelta β L_lip m := by
  rw [cellBump_def]; have hw := S_lay.cellWidth_pos m
  have hnorm : ‖x - S_lay.microCenter m j‖ ≤ S_lay.cellWidth m / 4 := by
    simpa [microBall_def, Metric.mem_closedBall, dist_eq_norm] using hx
  have hle : (S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hw.le)).trans_eq (by field_simp [hw.ne'])
  rw [bumpPhi_eq_one_of_le_quarter hle, Real.one_rpow, mul_one]

/-- Boundary decay bound: `0 ≤ cellBump x ≤ D_φ * 4^β * (w_m / 2 - ‖x - q_{m,j}‖)^β`. -/
theorem cellBump_le_boundary_dist {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip) (m : Fin M)
    (j : Fin (S_lay.numCells m)) {x : Fin d → ℝ}
    (hx : ‖x - S_lay.microCenter m j‖ < S_lay.cellWidth m / 2) :
    0 ≤ S_lay.cellBump β L_lip m j x ∧ S_lay.cellBump β L_lip m j x ≤
      bumpConst β L_lip * (4 : ℝ) ^ β *
        (S_lay.cellWidth m / 2 - ‖x - S_lay.microCenter m j‖) ^ β := by
  have hw := S_lay.cellWidth_pos m
  have hphi_nn := (bumpPhi_mem_Icc ((S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖)).1
  refine ⟨by rw [cellBump_def]
             exact mul_nonneg (S_lay.stripeDelta_pos β hL m).le (Real.rpow_nonneg hphi_nn _), ?_⟩
  have hlt : (S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖ < 1 / 2 :=
    (mul_lt_mul_of_pos_left hx (inv_pos.mpr hw)).trans_eq (by field_simp [hw.ne'])
  have hlip := abs_bumpPhi_sub_le ((S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖) (1 / 2)
  rw [bumpPhi_of_ge_half le_rfl, sub_zero, abs_of_nonneg hphi_nn,
    abs_of_neg (sub_neg.mpr hlt), neg_sub] at hlip
  have hphi_le : bumpPhi ((S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖) ≤
      4 * (S_lay.cellWidth m)⁻¹ * (S_lay.cellWidth m / 2 - ‖x - S_lay.microCenter m j‖) := by
    have : 4 * (1 / 2 - (S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖) =
        4 * (S_lay.cellWidth m)⁻¹ * (S_lay.cellWidth m / 2 - ‖x - S_lay.microCenter m j‖) := by
      field_simp [hw.ne']
    linarith
  rw [cellBump_def, stripeDelta_def]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hphi_nn hphi_le hβ0.le)
    (mul_nonneg (bumpConst_pos β hL).le (Real.rpow_nonneg hw.le _))).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by norm_num) (by positivity),
    Real.inv_rpow hw.le]
  calc bumpConst β L_lip * S_lay.cellWidth m ^ β * ((4 : ℝ) ^ β * (S_lay.cellWidth m ^ β)⁻¹ *
        (S_lay.cellWidth m / 2 - ‖x - S_lay.microCenter m j‖) ^ β)
      = bumpConst β L_lip * (4 : ℝ) ^ β * (S_lay.cellWidth m ^ β * (S_lay.cellWidth m ^ β)⁻¹) *
          (S_lay.cellWidth m / 2 - ‖x - S_lay.microCenter m j‖) ^ β := by ring
    _ = _ := by rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hw β).ne', mul_one]

/-- Arm-`1` mean reward `f^{(1)}_{S,σ,i}`, active on stripes `m ≤ i`. -/
noncomputable def hardPosReward (β L_lip : ℝ)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) (x : Fin d → ℝ) : ℝ :=
  1 / 2 + ∑ m : Fin M with m ≤ i,
    ∑ j ∈ S m, (if σ m j then (1 : ℝ) else -1) * S_lay.cellBump β L_lip m j x

theorem hardPosReward_def (β L_lip : ℝ)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) (x : Fin d → ℝ) :
    S_lay.hardPosReward β L_lip S σ i x = 1 / 2 + ∑ m : Fin M with m ≤ i,
      ∑ j ∈ S m, (if σ m j then (1 : ℝ) else -1) * S_lay.cellBump β L_lip m j x := by rfl

theorem hardPosReward_eq_single_of_lt {β : ℝ} (hβ0 : 0 < β) (L_lip : ℝ)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M)
    {m₀ : Fin M} {j₀ : Fin (S_lay.numCells m₀)} {x : Fin d → ℝ}
    (hx : ‖x - S_lay.microCenter m₀ j₀‖ < S_lay.cellWidth m₀ / 2) :
    S_lay.hardPosReward β L_lip S σ i x =
      1 / 2 + if m₀ ≤ i ∧ j₀ ∈ S m₀ then
        (if σ m₀ j₀ then (1 : ℝ) else -1) * S_lay.cellBump β L_lip m₀ j₀ x else 0 := by
  rw [hardPosReward_def]; congr 1
  have hv {m : Fin M} {j : Fin (S_lay.numCells m)}
      (hne : (⟨m, j⟩ : Σ m, Fin (S_lay.numCells m)) ≠ ⟨m₀, j₀⟩) :
      S_lay.cellBump β L_lip m j x = 0 :=
    S_lay.cellBump_eq_zero_of_ge hβ0 L_lip m j (S_lay.norm_sub_microCenter_ge_of_ne hne.symm hx)
  by_cases hm : m₀ ≤ i
  · rw [Finset.sum_eq_single m₀
      (fun m _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hv (fun h ↦ hne (congrArg Sigma.fst h)), mul_zero])
      (fun hnot ↦ (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ m₀, hm⟩)).elim)]
    by_cases hj : j₀ ∈ S m₀ <;> simp only [hm, hj, and_self, and_false, ↓reduceIte]
    · exact Finset.sum_eq_single j₀ (fun j _ hne ↦ by
        rw [hv (fun h ↦ hne (by cases h; rfl)), mul_zero]) (fun hnot ↦ (hnot hj).elim)
    · exact Finset.sum_eq_zero fun j hjS ↦ by
        rw [hv (fun h ↦ hj (by cases h; exact hjS)), mul_zero]
  · simp only [hm, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hmF ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hmne : m ≠ m₀ := fun heq ↦ hm (heq ▸ (Finset.mem_filter.1 hmF).2)
    rw [hv (fun h ↦ hmne (congrArg Sigma.fst h)), mul_zero]

theorem hardPosReward_on_microBall {β : ℝ} (hβ0 : 0 < β) (L_lip : ℝ)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M)
    {m : Fin M} {j : Fin (S_lay.numCells m)} {x : Fin d → ℝ}
    (hx : x ∈ S_lay.microBall m j) :
    S_lay.hardPosReward β L_lip S σ i x = 1 / 2 + if m ≤ i ∧ j ∈ S m then
      (if σ m j then (1 : ℝ) else -1) * S_lay.stripeDelta β L_lip m else 0 := by
  have hnorm : ‖x - S_lay.microCenter m j‖ ≤ S_lay.cellWidth m / 4 := by
    simpa [microBall_def, Metric.mem_closedBall, dist_eq_norm] using hx
  rw [S_lay.hardPosReward_eq_single_of_lt hβ0 L_lip S σ i
      (lt_of_le_of_lt hnorm (by linarith [S_lay.cellWidth_pos m])),
    S_lay.cellBump_eq_stripeDelta_of_mem_microBall β L_lip m j hx]

theorem hardPosReward_eq_half_of_forall_ge {β : ℝ} (hβ0 : 0 < β) (L_lip : ℝ)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) {x : Fin d → ℝ}
    (hx : ∀ m j, S_lay.cellWidth m / 2 ≤ ‖x - S_lay.microCenter m j‖) :
    S_lay.hardPosReward β L_lip S σ i x = 1 / 2 := by
  rw [hardPosReward_def, Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [S_lay.cellBump_eq_zero_of_ge hβ0 L_lip m j (hx m j), mul_zero], add_zero]

theorem hardPosReward_mem_Icc {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) (x : Fin d → ℝ) :
    S_lay.hardPosReward β L_lip S σ i x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hex : ∃ m j, ‖x - S_lay.microCenter m j‖ < S_lay.cellWidth m / 2
  · rcases hex with ⟨m₀, j₀, hx⟩; rw [S_lay.hardPosReward_eq_single_of_lt hβ0 L_lip S σ i hx]
    have hphi := bumpPhi_mem_Icc ((S_lay.cellWidth m₀)⁻¹ * ‖x - S_lay.microCenter m₀ j₀‖)
    have hbmp : |S_lay.cellBump β L_lip m₀ j₀ x| ≤ 1 / 4 := by
      rw [cellBump_def, abs_of_nonneg (mul_nonneg (S_lay.stripeDelta_pos β hL m₀).le
        (Real.rpow_nonneg hphi.1 _))]
      exact (mul_le_mul (S_lay.stripeDelta_le_quarter hβ0.le L_lip m₀)
        (Real.rpow_le_one hphi.1 hphi.2 hβ0.le) (Real.rpow_nonneg hphi.1 _)
        (by norm_num)).trans_eq (mul_one _)
    have habs := abs_le.1 hbmp; split_ifs <;> constructor <;> linarith
  · push Not at hex
    rw [S_lay.hardPosReward_eq_half_of_forall_ge hβ0 L_lip S σ i hex]; constructor <;> norm_num

theorem measurable_hardPosReward {β : ℝ} (hβ0 : 0 < β) (L_lip : ℝ)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) :
    Measurable (S_lay.hardPosReward β L_lip S σ i) := by
  rw [funext (S_lay.hardPosReward_def β L_lip S σ i)]
  refine measurable_const.add (Finset.measurable_sum _ fun m _ ↦
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_)
  change Measurable fun x ↦ S_lay.stripeDelta β L_lip m *
    bumpPhi ((S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖) ^ β
  exact measurable_const.mul ((Continuous.rpow_const
    (continuous_bumpPhi.comp (continuous_const.mul (continuous_norm.comp
      (continuous_id.sub continuous_const)))) fun _ ↦ Or.inr hβ0.le).measurable)

private noncomputable def bernoulliRealKernel {α : Type*} [MeasurableSpace α]
    (p : α → unitInterval) (hp : Measurable p) : Kernel α ℝ where
  toFun a := bernoulliMeasure (1 : ℝ) 0 (p a)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_; classical
    simp_rw [bernoulliMeasure_apply _ hs]
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s <;> simp only [h1, h0, ↓reduceIte]
    · exact measurable_const
    · rw [show (fun b : α ↦ ((unitInterval.toNNReal (p b) : ℝ≥0) : ℝ≥0∞)) =
          fun b ↦ ENNReal.ofReal (p b : ℝ) from
          funext fun b ↦ (ENNReal.ofReal_eq_coe_nnreal (p b).2.1).symm]
      exact ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp hp)
    · rw [show (fun b : α ↦ ((unitInterval.toNNReal (unitInterval.symm (p b)) : ℝ≥0) : ℝ≥0∞)) =
          fun b ↦ ENNReal.ofReal (1 - (p b : ℝ)) from
          funext fun b ↦ (ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm (p b)).2.1).symm]
      exact ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_subtype_coe.comp hp))
    · exact measurable_const

private instance isMarkovKernel_bernoulliRealKernel {α : Type*} [MeasurableSpace α]
    (p : α → unitInterval) (hp : Measurable p) : IsMarkovKernel (bernoulliRealKernel p hp) :=
  ⟨fun a ↦ by change IsProbabilityMeasure (bernoulliMeasure (1 : ℝ) 0 (p a)); infer_instance⟩

/-- Conditional joint Bernoulli reward kernel `(Ber(f^{(1)}(x)), Ber(1/2))` on `{0, 1}^2`. -/
noncomputable def hardRewardKernel {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) :
    Kernel (Fin d → ℝ) (ℝ × ℝ) :=
  let p : (Fin d → ℝ) → unitInterval := fun x ↦
    ⟨S_lay.hardPosReward β L_lip S σ i x, S_lay.hardPosReward_mem_Icc hβ0 hL S σ i x⟩
  bernoulliRealKernel p (S_lay.measurable_hardPosReward hβ0 L_lip S σ i).subtype_mk ×ₖ
    Kernel.const (Fin d → ℝ) (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩)

/-- Hard-instance two-armed contextual bandit environment `(P_X, f^{(1)}_{S,σ,i}, 1/2)`. -/
noncomputable def hardBandit {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) :
    ContextualBandit d where
  covariateLaw := S_lay.hardCovariateLaw
  rewardKernel := S_lay.hardRewardKernel hβ0 hL S σ i
  isProbabilityMeasure_covariateLaw := inferInstance
  support_covariateLaw := S_lay.hardCovariateLaw_compl_unitCube
  isMarkovKernel_rewardKernel := by dsimp only [hardRewardKernel]; infer_instance
  support_rewardKernel := fun x ↦ by
    dsimp only [hardRewardKernel]; rw [Kernel.prod_apply, Kernel.const_apply]
    have hm : MeasurableSet (Set.Icc (0 : ℝ) 1) := isClosed_Icc.measurableSet
    refine (prob_compl_eq_zero_iff (hm.prod hm)).2 ?_
    change ((bernoulliMeasure (1 : ℝ) 0 _).prod (bernoulliMeasure (1 : ℝ) 0 _))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1
    rw [Measure.prod_prod, bernoulliMeasure_apply_of_mem_of_mem _ hm (by simp) (by simp),
      bernoulliMeasure_apply_of_mem_of_mem _ hm (by simp) (by simp), mul_one]

@[simp, grind =]
theorem hardBandit_covariateLaw {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) :
    (S_lay.hardBandit hβ0 hL S σ i).covariateLaw = S_lay.hardCovariateLaw := by rfl

@[simp, grind =]
theorem hardBandit_rewardKernel {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) :
    (S_lay.hardBandit hβ0 hL S σ i).rewardKernel = S_lay.hardRewardKernel hβ0 hL S σ i := by rfl

/-- Evaluation of `hardRewardKernel` at a covariate `x`. -/
theorem hardRewardKernel_apply {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) (x : Fin d → ℝ) :
    S_lay.hardRewardKernel hβ0 hL S σ i x =
      (bernoulliMeasure (1 : ℝ) 0
        ⟨S_lay.hardPosReward β L_lip S σ i x, S_lay.hardPosReward_mem_Icc hβ0 hL S σ i x⟩).prod
        (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) := by
  dsimp only [hardRewardKernel]
  exact (Kernel.prod_apply _ _ x).trans (by rw [Kernel.const_apply]; rfl)

@[simp, grind =]
theorem meanReward_hardBandit_true {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) (x : Fin d → ℝ) :
    meanReward (S_lay.hardBandit hβ0 hL S σ i) true x = S_lay.hardPosReward β L_lip S σ i x := by
  rw [meanReward_def]; change ∫ y : ℝ × ℝ, y.1 ∂((S_lay.hardRewardKernel hβ0 hL S σ i) x) = _
  dsimp only [hardRewardKernel]; rw [Kernel.prod_apply, Kernel.const_apply]
  rw [show (fun y : ℝ × ℝ ↦ y.1) = fun y ↦ y.1 * (1 : ℝ) from funext fun y ↦ by ring,
    integral_prod_mul (f := fun u : ℝ ↦ u) (g := fun _ : ℝ ↦ (1 : ℝ))]
  simp only [integral_const, probReal_univ, one_smul, mul_one]
  change ∫ u : ℝ, u ∂(bernoulliMeasure (1 : ℝ) 0 _) = _; rw [integral_bernoulliMeasure]; simp

@[simp, grind =]
theorem meanReward_hardBandit_false {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) (x : Fin d → ℝ) :
    meanReward (S_lay.hardBandit hβ0 hL S σ i) false x = 1 / 2 := by
  rw [meanReward_def]; change ∫ y : ℝ × ℝ, y.2 ∂((S_lay.hardRewardKernel hβ0 hL S σ i) x) = _
  dsimp only [hardRewardKernel]; rw [Kernel.prod_apply, Kernel.const_apply]
  rw [show (fun y : ℝ × ℝ ↦ y.2) = fun y ↦ (1 : ℝ) * y.2 from funext fun y ↦ by ring,
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun v : ℝ ↦ v)]
  simp only [integral_const, probReal_univ, one_smul, one_mul, integral_bernoulliMeasure]
  norm_num

/-- **Global `(β, L)`-Hölder smoothness of `hardBandit`**. -/
theorem isHolderSmooth_hardBandit {β L_lip : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) :
    IsHolderSmooth (meanReward (S_lay.hardBandit hβ0 hL S σ i)) β L_lip := by
  rw [isHolderSmooth_def]; refine ⟨hβ0, hβ1, hL, fun k x _ x' _ ↦ ?_⟩; cases k
  · simp only [meanReward_hardBandit_false, sub_self, abs_zero]
    exact mul_nonneg hL.le (Real.rpow_nonneg (norm_nonneg _) _)
  · simp only [meanReward_hardBandit_true]
    have hinf_le : ‖x - x'‖ ^ β ≤ ‖toEuclidean x - toEuclidean x'‖ ^ β := by
      rw [← toEuclidean_sub]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_euclideanNorm _) hβ0.le
    suffices hinf : |S_lay.hardPosReward β L_lip S σ i x -
        S_lay.hardPosReward β L_lip S σ i x'| ≤ L_lip * ‖x - x'‖ ^ β from
      hinf.trans (mul_le_mul_of_nonneg_left hinf_le hL.le)
    have hcoeff := two_mul_four_rpow_mul_bumpConst_le β L_lip; have hD_pos := bumpConst_pos β hL
    have hsgn : ∀ b : Bool, |(if b then (1 : ℝ) else -1)| = 1 := fun b ↦ by cases b <;> norm_num
    have hone_side : (4 : ℝ) ^ β * bumpConst β L_lip ≤ L_lip := by
      linarith [show 0 < (4 : ℝ) ^ β * bumpConst β L_lip by positivity]
    have hterm_bd {m : Fin M} {j : Fin (S_lay.numCells m)} {z : Fin d → ℝ} {B : ℝ}
        (hz : ‖z - S_lay.microCenter m j‖ < S_lay.cellWidth m / 2)
        (hB : S_lay.cellWidth m / 2 - ‖z - S_lay.microCenter m j‖ ≤ B) :
        |(if m ≤ i ∧ j ∈ S m then
          (if σ m j then (1 : ℝ) else -1) * S_lay.cellBump β L_lip m j z else 0)| ≤
          (4 : ℝ) ^ β * bumpConst β L_lip * B ^ β := by
      have hb := S_lay.cellBump_le_boundary_dist hβ0 hL m j hz
      by_cases hact : m ≤ i ∧ j ∈ S m
      · simp only [hact, and_self, ↓reduceIte, abs_mul, hsgn, one_mul, abs_of_nonneg hb.1]
        rw [mul_comm (bumpConst β L_lip) ((4 : ℝ) ^ β)] at hb
        exact hb.2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_pos.mpr hz).le hB hβ0.le) (by positivity))
      · simp only [hact, ↓reduceIte, abs_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg ((sub_pos.mpr hz).le.trans hB) _)
    have h_one {u v : Fin d → ℝ} {m : Fin M} {j : Fin (S_lay.numCells m)}
        (hu : ‖u - S_lay.microCenter m j‖ < S_lay.cellWidth m / 2)
        (hv : ∀ m' j', S_lay.cellWidth m' / 2 ≤ ‖v - S_lay.microCenter m' j'‖) :
        |S_lay.hardPosReward β L_lip S σ i u - S_lay.hardPosReward β L_lip S σ i v| ≤
          L_lip * ‖u - v‖ ^ β := by
      rw [S_lay.hardPosReward_eq_single_of_lt hβ0 L_lip S σ i hu,
        S_lay.hardPosReward_eq_half_of_forall_ge hβ0 L_lip S σ i hv, add_sub_cancel_left]
      have htri : ‖v - S_lay.microCenter m j‖ ≤ ‖u - S_lay.microCenter m j‖ + ‖u - v‖ := by
        simpa [sub_sub_sub_cancel_left] using norm_sub_le (u - S_lay.microCenter m j) (u - v)
      exact (hterm_bd hu (by linarith [hv m j])).trans
        (mul_le_mul_of_nonneg_right hone_side (Real.rpow_nonneg (norm_nonneg _) _))
    by_cases hex : ∃ m j, ‖x - S_lay.microCenter m j‖ < S_lay.cellWidth m / 2 <;>
      by_cases hex' : ∃ m j, ‖x' - S_lay.microCenter m j‖ < S_lay.cellWidth m / 2
    · rcases hex with ⟨m₁, j₁, hx₁⟩; rcases hex' with ⟨m₂, j₂, hx₂⟩
      rw [S_lay.hardPosReward_eq_single_of_lt hβ0 L_lip S σ i hx₁,
        S_lay.hardPosReward_eq_single_of_lt hβ0 L_lip S σ i hx₂, add_sub_add_left_eq_sub]
      by_cases hsame : (⟨m₁, j₁⟩ : Σ m, Fin (S_lay.numCells m)) = ⟨m₂, j₂⟩
      · cases hsame; by_cases hact : m₁ ≤ i ∧ j₁ ∈ S m₁
        · simp only [hact, and_self, ↓reduceIte]; have hw := S_lay.cellWidth_pos m₁
          rw [← mul_sub, abs_mul, hsgn, one_mul, cellBump_def, cellBump_def, ← mul_sub, abs_mul,
            abs_of_pos (S_lay.stripeDelta_pos β hL m₁)]
          have hnorm_lip : |(S_lay.cellWidth m₁)⁻¹ * ‖x - S_lay.microCenter m₁ j₁‖ -
              (S_lay.cellWidth m₁)⁻¹ * ‖x' - S_lay.microCenter m₁ j₁‖| ≤
              (S_lay.cellWidth m₁)⁻¹ * ‖x - x'‖ := by
            rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hw)]
            have hle := abs_norm_sub_norm_le
              (x - S_lay.microCenter m₁ j₁) (x' - S_lay.microCenter m₁ j₁)
            rw [sub_sub_sub_cancel_right] at hle
            exact mul_le_mul_of_nonneg_left hle (by positivity)
          have hphi_bd := (abs_bumpPhi_rpow_sub_le hβ0 hβ1 _ _).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) hnorm_lip hβ0.le) (by positivity))
          refine (mul_le_mul_of_nonneg_left hphi_bd (S_lay.stripeDelta_pos β hL m₁).le).trans ?_
          rw [stripeDelta_def, Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow hw.le]
          calc bumpConst β L_lip * S_lay.cellWidth m₁ ^ β *
                ((4 : ℝ) ^ β * ((S_lay.cellWidth m₁ ^ β)⁻¹ * ‖x - x'‖ ^ β))
              = (4 : ℝ) ^ β * bumpConst β L_lip *
                  (S_lay.cellWidth m₁ ^ β * (S_lay.cellWidth m₁ ^ β)⁻¹) * ‖x - x'‖ ^ β := by ring
            _ ≤ L_lip * ‖x - x'‖ ^ β := by
                rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hw β).ne', mul_one]
                exact mul_le_mul_of_nonneg_right hone_side (Real.rpow_nonneg (norm_nonneg _) _)
        · simp only [hact, ↓reduceIte, sub_self, abs_zero]
          exact mul_nonneg hL.le (Real.rpow_nonneg (norm_nonneg _) _)
      · have hsep := S_lay.boundary_dist_add_le_norm hsame (x := x) (x' := x')
        have ht1 := hterm_bd hx₁ (B := ‖x - x'‖) (by linarith [sub_pos.mpr hx₂])
        have ht2 := hterm_bd hx₂ (B := ‖x - x'‖) (by linarith [sub_pos.mpr hx₁])
        refine (abs_sub _ _).trans ((add_le_add ht1 ht2).trans ?_); rw [← two_mul]
        convert mul_le_mul_of_nonneg_right hcoeff
          (Real.rpow_nonneg (norm_nonneg (x - x')) β) using 1; ring
    · rcases hex with ⟨m₁, j₁, hx₁⟩; push Not at hex'; exact h_one hx₁ hex'
    · push Not at hex; rcases hex' with ⟨m₂, j₂, hx₂⟩
      rw [abs_sub_comm, norm_sub_rev x x']; exact h_one hx₂ hex
    · push Not at hex hex'
      rw [S_lay.hardPosReward_eq_half_of_forall_ge hβ0 L_lip S σ i hex,
        S_lay.hardPosReward_eq_half_of_forall_ge hβ0 L_lip S σ i hex', sub_self, abs_zero]
      exact mul_nonneg hL.le (Real.rpow_nonneg (norm_nonneg _) _)

/-! ### Margin-set measure and Tsybakov margin verification -/

/-- Exact `P_X`-measure of `{x | 0 < |f^{(1)}(x) - f^{(-1)}(x)| ≤ δ}` on any `StripeLayout`. -/
theorem hardCovariateLaw_real_marginSet {β L_lip : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) (δ : ℝ) :
    let P := S_lay.hardBandit hβ0 hL S σ i
    S_lay.hardCovariateLaw.real
      {x | 0 < |meanReward P true x - meanReward P false x| ∧
        |meanReward P true x - meanReward P false x| ≤ δ} =
      ∑ m : Fin M with m ≤ i ∧ S_lay.stripeDelta β L_lip m ≤ δ,
        ((S m).card : ℝ) * S_lay.cellWidth m ^ d := by
  intro P; let E : Set (Fin d → ℝ) := {x | 0 < |meanReward P true x - meanReward P false x| ∧
    |meanReward P true x - meanReward P false x| ≤ δ}
  have hE_meas : MeasurableSet E := by
    have hd : Measurable fun x ↦ |meanReward P true x - meanReward P false x| :=
      continuous_abs.measurable.comp ((measurable_meanReward P true).sub
        (measurable_meanReward P false))
    exact (measurableSet_lt measurable_const hd).inter (measurableSet_le hd measurable_const)
  classical
  let act : Finset (Σ m : Fin M, Fin (S_lay.numCells m)) :=
    (Finset.univ.filter fun m : Fin M ↦ m ≤ i ∧ S_lay.stripeDelta β L_lip m ≤ δ).sigma S
  have hval_on {m : Fin M} {j : Fin (S_lay.numCells m)} {x : Fin d → ℝ}
      (hxB : x ∈ S_lay.microBall m j) : |meanReward P true x - meanReward P false x| =
        if m ≤ i ∧ j ∈ S m then S_lay.stripeDelta β L_lip m else 0 := by
    simp only [P, meanReward_hardBandit_true, meanReward_hardBandit_false]
    rw [S_lay.hardPosReward_on_microBall hβ0 L_lip S σ i hxB, add_sub_cancel_left]
    by_cases hact : m ≤ i ∧ j ∈ S m
    · simp only [hact, and_self, ↓reduceIte, abs_mul,
        show |(if σ m j then (1 : ℝ) else -1)| = 1 by cases σ m j <;> norm_num, one_mul,
        abs_of_pos (S_lay.stripeDelta_pos β hL m)]
    · simp [hact]
  have hinter : E ∩ S_lay.supportUnion = ⋃ p ∈ act, S_lay.microBall p.1 p.2 := by
    ext x; constructor
    · rintro ⟨hxE, hxU⟩; rw [supportUnion_def, Set.mem_iUnion] at hxU
      rcases hxU with ⟨m, hxU⟩; rw [Set.mem_iUnion] at hxU; rcases hxU with ⟨j, hxB⟩
      have hact : m ≤ i ∧ j ∈ S m := by
        by_contra hnot; have h0 := hval_on hxB
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at h0; linarith [hxE.1]
      exact Set.mem_biUnion (x := (⟨m, j⟩ : Σ m, Fin (S_lay.numCells m)))
        (Finset.mem_sigma.2 ⟨Finset.mem_filter.2
          ⟨Finset.mem_univ m, hact.1, by simpa [hval_on hxB, hact] using hxE.2⟩, hact.2⟩) hxB
    · intro hxA; rcases Set.mem_iUnion₂.1 hxA with ⟨p, hp, hxB⟩
      rcases Finset.mem_sigma.1 hp with ⟨hmF, hjS⟩
      rcases (Finset.mem_filter.1 hmF).2 with ⟨hm_le, hdel_le⟩
      have hv := hval_on hxB; simp only [hm_le, hjS, and_self, ↓reduceIte] at hv
      exact ⟨⟨by rw [hv]; exact S_lay.stripeDelta_pos β hL p.1, by rw [hv]; exact hdel_le⟩,
        by rw [supportUnion_def]; exact Set.mem_iUnion.2 ⟨p.1, Set.mem_iUnion.2 ⟨p.2, hxB⟩⟩⟩
  have hsubU : (⋃ p ∈ act, S_lay.microBall p.1 p.2) ⊆ S_lay.supportUnion :=
    Set.iUnion₂_subset fun p _ ↦ by
      rw [supportUnion_def]
      exact Set.subset_iUnion_of_subset p.1 (Set.subset_iUnion_of_subset p.2 subset_rfl)
  have heq_enn : S_lay.hardCovariateLaw E =
      S_lay.hardCovariateLaw (⋃ p ∈ act, S_lay.microBall p.1 p.2) := by
    rw [hardCovariateLaw_def, smul_apply, smul_apply, Measure.restrict_apply hE_meas,
      Measure.restrict_apply (act.measurableSet_biUnion fun p _ ↦ S_lay.measurableSet_microBall
        p.1 p.2), hinter, Set.inter_eq_self_of_subset_left hsubU]
  rw [measureReal_def, heq_enn, measure_biUnion_finset (fun _ _ _ _ hne ↦ S_lay.disjoint_microBall
    hne) fun p _ ↦ S_lay.measurableSet_microBall p.1 p.2]
  simp_rw [S_lay.hardCovariateLaw_microBall]; rw [Finset.sum_sigma]
  have hinner : (∑ m ∈ Finset.univ.filter (fun m ↦ m ≤ i ∧ S_lay.stripeDelta β L_lip m ≤ δ),
        ∑ _j ∈ S m, ENNReal.ofReal (S_lay.cellWidth m ^ d)) =
      ENNReal.ofReal (∑ m ∈ Finset.univ.filter (fun m ↦ m ≤ i ∧ S_lay.stripeDelta β L_lip m ≤ δ),
        ((S m).card : ℝ) * S_lay.cellWidth m ^ d) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (S_lay.cellWidth_pos m).le _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hinner, ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (S_lay.cellWidth_pos m).le _))]

/-- For `α = ⊤`, `hardBandit` satisfies `HasMargin ... ⊤ δ₀ D₀` whenever active nonempty
stripes `m ≤ i` have bump height `δ₀ < stripeDelta β L_lip m`. -/
theorem hasMargin_hardBandit_top {β L_lip δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M)
    (hgap : ∀ m : Fin M, m ≤ i → (S m).Nonempty → δ₀ < S_lay.stripeDelta β L_lip m) :
    HasMargin S_lay.hardCovariateLaw (meanReward (S_lay.hardBandit hβ0 hL S σ i)) ⊤ δ₀ D₀ := by
  rw [hasMargin_def]; refine ⟨hδ₀, hD₀, fun δ hδ ↦ ?_⟩
  rw [marginBound_top, S_lay.hardCovariateLaw_real_marginSet hβ0 hL S σ i δ]
  refine le_of_eq (Finset.sum_eq_zero fun m hmF ↦ ?_)
  rcases (Finset.mem_filter.1 hmF).2 with ⟨hm_le, _⟩
  by_cases hne : (S m).Nonempty
  · linarith [hgap m hm_le hne, hδ.2]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- General finite-`α` criterion for `HasMargin` on `hardBandit`. -/
theorem hasMargin_hardBandit_of_sum_le {β L_lip δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀) (a : ℝ≥0)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M)
    (hsum : ∀ δ ∈ Set.Icc (0 : ℝ) δ₀,
      (∑ m : Fin M with m ≤ i ∧ S_lay.stripeDelta β L_lip m ≤ δ,
        ((S m).card : ℝ) * S_lay.cellWidth m ^ d) ≤ D₀ * δ ^ (a : ℝ)) :
    HasMargin S_lay.hardCovariateLaw
      (meanReward (S_lay.hardBandit hβ0 hL S σ i)) (a : ℝ≥0∞) δ₀ D₀ := by
  rw [hasMargin_def]; refine ⟨hδ₀, hD₀, fun δ hδ ↦ ?_⟩
  rw [marginBound_coe, S_lay.hardCovariateLaw_real_marginSet hβ0 hL S σ i δ]; exact hsum δ hδ

private theorem width_pow_d_le_bumpConst_mul {d : ℕ} {w β Dφ δ a : ℝ} (hw : 0 < w)
    (hβ0 : 0 < β) (hDφ0 : 0 < Dφ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : a ≤ (d : ℝ) / β)
    (hwβ : Dφ * w ^ β ≤ δ) : w ^ d ≤ Dφ ^ (-(d : ℝ) / β) * δ ^ a := by
  have h1 : w ^ d ≤ (δ / Dφ) ^ ((d : ℝ) / β) := by
    rw [← Real.rpow_natCast]
    calc w ^ (d : ℝ) = (w ^ β) ^ ((d : ℝ) / β) := by
          rw [← Real.rpow_mul hw.le, mul_div_cancel₀ _ hβ0.ne']
      _ ≤ _ := Real.rpow_le_rpow (by positivity) ((le_div_iff₀' hDφ0).2 hwβ) (by positivity)
  have h2 : (δ / Dφ) ^ ((d : ℝ) / β) = Dφ ^ (-(d : ℝ) / β) * δ ^ ((d : ℝ) / β) := by
    rw [div_eq_mul_inv, Real.mul_rpow hδ.le (inv_nonneg.mpr hDφ0.le), Real.inv_rpow hDφ0.le,
      ← Real.rpow_neg hDφ0.le, show -((d : ℝ) / β) = -(d : ℝ) / β by ring, mul_comm]
  exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ha) (by positivity)))

private theorem geom_width_pow_sum_le {F : Finset (Fin M)} (hF : F.Nonempty) {i : Fin M}
    (hm_pos : ∀ m ∈ F, 1 ≤ m.val) (hm_le : ∀ m ∈ F, m ≤ i)
    (hw_geom : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁.val < m₂.val → m₂ ≤ i →
      2 * S_lay.cellWidth m₂ ≤ S_lay.cellWidth m₁) :
    ∑ m ∈ F, S_lay.cellWidth m ^ d ≤ 2 * S_lay.cellWidth (F.min' hF) ^ d := by
  let m₀ := F.min' hF; have hm₀ := Finset.min'_mem F hF
  have hw_step (k : ℕ) (hk : m₀.val + k ≤ i.val) :
      S_lay.cellWidth ⟨m₀.val + k, lt_of_le_of_lt hk i.isLt⟩ ≤
        S_lay.cellWidth m₀ * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => rw [show (⟨m₀.val + 0, _⟩ : Fin M) = m₀ from Fin.ext (by simp), pow_zero, mul_one]
    | succ k ih =>
      let mp : Fin M := ⟨m₀.val + k, lt_of_le_of_lt (by omega) i.isLt⟩
      let mc : Fin M := ⟨m₀.val + (k + 1), lt_of_le_of_lt hk i.isLt⟩
      have h2 := hw_geom mp mc (by dsimp [mp]; have := hm_pos m₀ hm₀; omega)
        (by dsimp [mp, mc]; omega) (Fin.le_def.2 hk)
      calc S_lay.cellWidth mc ≤ S_lay.cellWidth mp * (1 / 2 : ℝ) := by linarith
        _ ≤ (S_lay.cellWidth m₀ * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) := by gcongr; exact ih (by omega)
        _ = S_lay.cellWidth m₀ * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ, mul_assoc]
  have hpt (m : Fin M) (hmF : m ∈ F) :
      S_lay.cellWidth m ^ d ≤ (S_lay.cellWidth m₀ * (1 / 2 : ℝ) ^ (m.val - m₀.val)) ^ d := by
    have hm_ge := Finset.min'_le F m hmF; have hmi := hm_le m hmF
    refine pow_le_pow_left₀ (S_lay.cellWidth_pos m).le ?_ d
    conv_lhs => rw [show m = ⟨m₀.val + (m.val - m₀.val), lt_of_le_of_lt (by omega) i.isLt⟩
      from Fin.ext (Nat.add_sub_cancel' hm_ge).symm]
    exact hw_step (m.val - m₀.val) (by omega)
  have himg : F.image (fun m : Fin M ↦ m.val - m₀.val) ⊆ Finset.range (i.val + 1 - m₀.val) :=
    fun k hk ↦ by
      rcases Finset.mem_image.1 hk with ⟨m, hmF, rfl⟩
      have := Finset.min'_le F m hmF; have := hm_le m hmF; exact Finset.mem_range.2 (by omega)
  have hinj : (F : Set (Fin M)).InjOn (fun m : Fin M ↦ m.val - m₀.val) :=
    fun m₁ hm₁ m₂ hm₂ heq ↦ by
      have := Finset.min'_le F m₁ hm₁; have := Finset.min'_le F m₂ hm₂
      exact Fin.ext (by dsimp only at heq; omega)
  have hgeom : ∑ k ∈ Finset.range (i.val + 1 - m₀.val), (1 / 2 : ℝ) ^ k ≤ 2 := by
    have := geom_sum_mul_neg (1 / 2 : ℝ) (i.val + 1 - m₀.val)
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i.val + 1 - m₀.val) by positivity]
  calc ∑ m ∈ F, S_lay.cellWidth m ^ d
      ≤ ∑ m ∈ F, (S_lay.cellWidth m₀ * (1 / 2 : ℝ) ^ (m.val - m₀.val)) ^ d := Finset.sum_le_sum hpt
    _ = ∑ k ∈ F.image (fun m : Fin M ↦ m.val - m₀.val),
          (S_lay.cellWidth m₀ * (1 / 2 : ℝ) ^ k) ^ d :=
        (Finset.sum_image (f := fun k : ℕ ↦ (S_lay.cellWidth m₀ * (1 / 2 : ℝ) ^ k) ^ d) hinj).symm
    _ ≤ ∑ k ∈ Finset.range (i.val + 1 - m₀.val), (S_lay.cellWidth m₀ * (1 / 2 : ℝ) ^ k) ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦
          pow_nonneg (mul_nonneg (S_lay.cellWidth_pos m₀).le (by positivity)) d
    _ = S_lay.cellWidth m₀ ^ d *
          ∑ k ∈ Finset.range (i.val + 1 - m₀.val), ((1 / 2 : ℝ) ^ k) ^ d := by
        simp_rw [mul_pow]; rw [← Finset.mul_sum]
    _ ≤ S_lay.cellWidth m₀ ^ d * ∑ k ∈ Finset.range (i.val + 1 - m₀.val), (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
          rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.le_mul_of_pos_right k S_lay.hd)) (pow_nonneg (S_lay.cellWidth_pos m₀).le _)
    _ ≤ 2 * S_lay.cellWidth m₀ ^ d := by
        linarith [mul_le_mul_of_nonneg_left hgeom (pow_nonneg (S_lay.cellWidth_pos m₀).le d)]

/-- Multi-stripe margin verification for finite `α_i ≤ d / β`. -/
theorem hasMargin_hardBandit_antitone {β L_lip δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
    (hM : 1 ≤ M) (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hD₀ : (3 : ℝ) * bumpConst β L_lip ^ (-(d : ℝ) / β) ≤ D₀)
    (α : Fin M → ℝ≥0∞) (i : Fin M) (hα_top : α i ≠ ⊤) (hα_le : (α i).toReal ≤ (d : ℝ) / β)
    (hα_anti : ∀ m : Fin M, 1 ≤ m.val → m ≤ i → α i ≤ α m)
    (hα_sub : ∀ m : Fin M, 1 ≤ m.val → m ≤ i → α m ≠ ⊤ ∧ (α m).toReal ≤ (d : ℝ) / β)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool)
    (hgap0 : δ₀ < S_lay.stripeDelta β L_lip ⟨0, hM⟩)
    (hcard : ∀ m : Fin M, 1 ≤ m.val → m ≤ i →
      ((S m).card : ℝ) ≤
        (M : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β) + 1)
    (hw_geom : ∀ (m₁ m₂ : Fin M), 1 ≤ m₁.val → m₁.val < m₂.val → m₂ ≤ i →
      2 * S_lay.cellWidth m₂ ≤ S_lay.cellWidth m₁) :
    HasMargin S_lay.hardCovariateLaw
      (meanReward (S_lay.hardBandit hβ0 hL S σ i)) (α i) δ₀ D₀ := by
  have hDφ_pos := bumpConst_pos β hL
  have hDφ1 : bumpConst β L_lip ≤ 1 := (bumpConst_le_quarter β L_lip).trans (by norm_num)
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le (by positivity) hD₀
  lift α i to ℝ≥0 using hα_top with a; simp only [ENNReal.coe_toReal] at hα_le
  refine S_lay.hasMargin_hardBandit_of_sum_le hβ0 hL hδ₀ hD₀_pos a S σ i fun δ hδ ↦ ?_
  classical
  let F : Finset (Fin M) :=
    Finset.univ.filter fun m : Fin M ↦ m ≤ i ∧ S_lay.stripeDelta β L_lip m ≤ δ
  by_cases hF : F.Nonempty
  · have hm_pos : ∀ m ∈ F, 1 ≤ m.val := fun m hmF ↦ by
      rcases (Finset.mem_filter.1 hmF).2 with ⟨_, _⟩; by_contra hm0
      have hmeq : m = ⟨0, hM⟩ := Fin.ext (Nat.eq_zero_of_not_pos hm0); subst hmeq; linarith [hδ.2]
    let m₀ := F.min' hF; have hm₀_del := (Finset.mem_filter.1 (Finset.min'_mem F hF)).2.2
    have hδ_pos : 0 < δ := lt_of_lt_of_le (S_lay.stripeDelta_pos β hL m₀) hm₀_del
    have hterm (m : Fin M) (hmF : m ∈ F) : ((S m).card : ℝ) * S_lay.cellWidth m ^ d ≤
        (M : ℝ)⁻¹ * (δ / bumpConst β L_lip) ^ (a : ℝ) + S_lay.cellWidth m ^ d := by
      have hm1 := hm_pos m hmF; rcases (Finset.mem_filter.1 hmF).2 with ⟨hm_le, hdel_m⟩
      rcases hα_sub m hm1 hm_le with ⟨hαm_top, _⟩
      have ha_le_αm := ENNReal.toReal_mono hαm_top (hα_anti m hm1 hm_le)
      have hw_pos := S_lay.cellWidth_pos m
      have hwβ : S_lay.cellWidth m ^ β ≤ δ / bumpConst β L_lip :=
        (le_div_iff₀' hDφ_pos).2 (by simpa [stripeDelta_def] using hdel_m)
      have hpow_le : S_lay.cellWidth m ^ ((α m).toReal * β) ≤
          (δ / bumpConst β L_lip) ^ (a : ℝ) :=
        calc S_lay.cellWidth m ^ ((α m).toReal * β)
            ≤ S_lay.cellWidth m ^ ((a : ℝ) * β) := Real.rpow_le_rpow_of_exponent_ge hw_pos
                (S_lay.cellWidth_le_one m) (mul_le_mul_of_nonneg_right ha_le_αm hβ0.le)
          _ = (S_lay.cellWidth m ^ β) ^ (a : ℝ) := by
              rw [mul_comm (a : ℝ) β, Real.rpow_mul hw_pos.le]
          _ ≤ (δ / bumpConst β L_lip) ^ (a : ℝ) := Real.rpow_le_rpow (by positivity) hwβ a.2
      have hmain : (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β) * S_lay.cellWidth m ^ d =
          S_lay.cellWidth m ^ ((α m).toReal * β) := by
        rw [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_add hw_pos]; congr 1; ring
      calc ((S m).card : ℝ) * S_lay.cellWidth m ^ d
          ≤ ((M : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β) + 1) *
              S_lay.cellWidth m ^ d :=
            mul_le_mul_of_nonneg_right (hcard m hm1 hm_le) (pow_nonneg hw_pos.le _)
        _ = (M : ℝ)⁻¹ * ((S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β) *
              S_lay.cellWidth m ^ d) + S_lay.cellWidth m ^ d := by ring
        _ ≤ (M : ℝ)⁻¹ * (δ / bumpConst β L_lip) ^ (a : ℝ) + S_lay.cellWidth m ^ d := by
            rw [hmain]; gcongr
    have hgeom_sum := S_lay.geom_width_pow_sum_le hF hm_pos
      (fun m hmF ↦ (Finset.mem_filter.1 hmF).2.1) hw_geom
    have hw0_pow := width_pow_d_le_bumpConst_mul (S_lay.cellWidth_pos m₀) hβ0 hDφ_pos hδ_pos
      (lt_of_le_of_lt hδ.2 hδ₀.2).le hα_le (by simpa [stripeDelta_def] using hm₀_del)
    have hratio_a : (δ / bumpConst β L_lip) ^ (a : ℝ) ≤
        bumpConst β L_lip ^ (-(d : ℝ) / β) * δ ^ (a : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hδ_pos.le (inv_nonneg.mpr hDφ_pos.le),
        Real.inv_rpow hDφ_pos.le, ← Real.rpow_neg hDφ_pos.le, mul_comm (δ ^ (a : ℝ)),
        show -(d : ℝ) / β = -((d : ℝ) / β) by ring]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hDφ_pos hDφ1 (neg_le_neg hα_le))
        (Real.rpow_nonneg hδ_pos.le _)
    have hcard_F : (F.card : ℝ) * (M : ℝ)⁻¹ ≤ 1 := by
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (F.card_le_univ.trans_eq (Fintype.card_fin M)))
        (inv_nonneg.mpr hM_pos.le)).trans_eq (mul_inv_cancel₀ hM_pos.ne')
    calc ∑ m ∈ F, ((S m).card : ℝ) * S_lay.cellWidth m ^ d
        ≤ ∑ m ∈ F, ((M : ℝ)⁻¹ * (δ / bumpConst β L_lip) ^ (a : ℝ) + S_lay.cellWidth m ^ d) :=
          Finset.sum_le_sum hterm
      _ = ((F.card : ℝ) * (M : ℝ)⁻¹) * (δ / bumpConst β L_lip) ^ (a : ℝ) +
            ∑ m ∈ F, S_lay.cellWidth m ^ d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ 1 * (δ / bumpConst β L_lip) ^ (a : ℝ) + 2 * S_lay.cellWidth m₀ ^ d := by gcongr
      _ ≤ (3 * bumpConst β L_lip ^ (-(d : ℝ) / β)) * δ ^ (a : ℝ) := by linarith
      _ ≤ D₀ * δ ^ (a : ℝ) := mul_le_mul_of_nonneg_right hD₀ (Real.rpow_nonneg hδ_pos.le _)
  · change ∑ m ∈ F, ((S m).card : ℝ) * S_lay.cellWidth m ^ d ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.1 hF, Finset.sum_empty]
    exact mul_nonneg hD₀_pos.le (Real.rpow_nonneg hδ.1 _)

end StripeLayout

/-! ### `prop_smooth_margin` on `equalStripeSpec` and `splitStripeSpec` -/

/-- General `envClass` membership for any `StripeLayout` with bounded density, stripe-`0` gap
above `δ₀`, and geometric decay of `cellWidth` across stripes `1 ≤ m ≤ i`. -/
theorem StripeLayout.hardBandit_mem_envClass {d M : ℕ} (S_lay : StripeLayout d M) (hM : 1 ≤ M)
    {β L_lip cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L_lip)
    (hbdd : HasBoundedDensity S_lay.hardCovariateLaw cLow cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hgap0 : δ₀ < S_lay.stripeDelta β L_lip ⟨0, hM⟩)
    (hD₀ : (3 : ℝ) * bumpConst β L_lip ^ (-(d : ℝ) / β) ≤ D₀)
    (α : Fin M → ℝ≥0∞) (hα0 : α ⟨0, hM⟩ = ⊤)
    (hα_sub : ∀ m : Fin M, 1 ≤ m.val → α m ≠ ⊤ ∧ (α m).toReal ≤ (d : ℝ) / β)
    (hα_anti : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁ ≤ m₂ → α m₂ ≤ α m₁)
    (hw_geom : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁.val < m₂.val →
      2 * S_lay.cellWidth m₂ ≤ S_lay.cellWidth m₁)
    (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
    (hcard : ∀ m : Fin M, 1 ≤ m.val →
      ((S m).card : ℝ) ≤
        (M : ℝ)⁻¹ * (S_lay.cellWidth m)⁻¹ ^ ((d : ℝ) - (α m).toReal * β) + 1)
    (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool) (i : Fin M) :
    S_lay.hardBandit hβ0 hL S σ i ∈ envClass d β L_lip cLow cHigh δ₀ D₀ (α i) := by
  rw [mem_envClass_iff]; refine ⟨hbdd, S_lay.isHolderSmooth_hardBandit hβ0 hβ1 hL S σ i, ?_⟩
  by_cases hi0 : i.val = 0
  · have hieq : i = ⟨0, hM⟩ := Fin.ext hi0; subst hieq; rw [hα0]
    have hDφ_pos := bumpConst_pos β hL
    refine S_lay.hasMargin_hardBandit_top hβ0 hL hδ₀ (lt_of_lt_of_le (by positivity) hD₀)
      S σ ⟨0, hM⟩ fun m hm _ ↦ ?_
    have hmeq : m = ⟨0, hM⟩ := Fin.ext (Nat.eq_zero_of_le_zero hm); subst hmeq; exact hgap0
  · exact S_lay.hasMargin_hardBandit_antitone hβ0 hL hM hδ₀ hD₀ α i
      (hα_sub i (Nat.pos_of_ne_zero hi0)).1 (hα_sub i (Nat.pos_of_ne_zero hi0)).2
      (fun m hm1 hmi ↦ hα_anti m i hm1 hmi) (fun m hm1 _ ↦ hα_sub m hm1) S σ hgap0
      (fun m hm1 _ ↦ hcard m hm1) (fun m₁ m₂ hm₁ hlt _ ↦ hw_geom m₁ m₂ hm₁ hlt)

private theorem inv_mul_le_of_two_mul {K z₁ z₂ : ℕ} (hK : 1 ≤ K) (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂)
    (hzz : 2 * z₁ ≤ z₂) : 2 * ((K * z₂ : ℕ) : ℝ)⁻¹ ≤ ((K * z₁ : ℕ) : ℝ)⁻¹ := by
  have h1 : (0 : ℝ) < (K * z₁ : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hK hz₁)
  have h2 : (0 : ℝ) < (K * z₂ : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hK hz₂)
  rw [show 2 * ((K * z₂ : ℕ) : ℝ)⁻¹ = (((K * z₂ : ℕ) : ℝ) / 2)⁻¹ by field_simp,
    inv_le_inv₀ (div_pos h2 (by norm_num)) h1]
  have hmul : (2 : ℝ) * (K * z₁ : ℕ) ≤ (K * z₂ : ℕ) := by
    exact_mod_cast (by calc 2 * (K * z₁) = K * (2 * z₁) := by ring
      _ ≤ K * z₂ := Nat.mul_le_mul_left K hzz)
  linarith

/-- **Proposition 6** (`main.tex:1088–1090`, equal-stripe layout). -/
theorem prop_smooth_margin_equalStripe {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) (hz0 : z ⟨0, hM⟩ = 1)
    {β L_lip cLow cHigh δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L_lip)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L_lip * (M : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L_lip ^ (-(d : ℝ) / β) ≤ D₀)
    (α : Fin M → ℝ≥0∞) (hα0 : α ⟨0, hM⟩ = ⊤)
    (hα_sub : ∀ m : Fin M, 1 ≤ m.val → α m ≠ ⊤ ∧ (α m).toReal ≤ (d : ℝ) / β)
    (hα_anti : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁ ≤ m₂ → α m₂ ≤ α m₁)
    (hz_geom : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁.val < m₂.val → 2 * z m₁ ≤ z m₂)
    (S : ∀ m : Fin M, Finset (Fin ((equalStripeSpec d M hd hM z hz).numCells m)))
    (hcard : ∀ m : Fin M, 1 ≤ m.val →
      ((S m).card : ℝ) ≤
        (M : ℝ)⁻¹ * ((equalStripeSpec d M hd hM z hz).cellWidth m)⁻¹ ^
          ((d : ℝ) - (α m).toReal * β) + 1)
    (σ : ∀ m : Fin M, Fin ((equalStripeSpec d M hd hM z hz).numCells m) → Bool) (i : Fin M) :
    (equalStripeSpec d M hd hM z hz).hardBandit hβ0 hL S σ i ∈
      envClass d β L_lip cLow cHigh δ₀ D₀ (α i) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine (equalStripeSpec d M hd hM z hz).hardBandit_mem_envClass hM hβ0 hβ1 hL
    (hasBoundedDensity_equalStripeSpec hd hM z hz hcLow_pos hcLow hcHigh) hδ₀ ?_ hD₀ α hα0
    hα_sub hα_anti ?_ S hcard σ i
  · rw [StripeLayout.stripeDelta_def, StripeLayout.cellWidth_def, equalStripeSpec_invWidth,
      equalStripeSpec_subdiv, hz0, mul_one, Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
    exact hδ₀_gap
  · intro m₁ m₂ hm₁ hlt
    rw [StripeLayout.cellWidth_def, StripeLayout.cellWidth_def, equalStripeSpec_invWidth,
      equalStripeSpec_subdiv, equalStripeSpec_invWidth, equalStripeSpec_subdiv]
    exact inv_mul_le_of_two_mul hM (hz m₁) (hz m₂) (hz_geom m₁ m₂ hm₁ hlt)

/-- **Proposition 6** (`main.tex:1088–1090`, `M`-independent split-stripe layout). -/
theorem prop_smooth_margin {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) {β L_lip cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L_lip)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L_lip * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L_lip ^ (-(d : ℝ) / β) ≤ D₀)
    (α : Fin M → ℝ≥0∞) (hα0 : α ⟨0, by omega⟩ = ⊤)
    (hα_sub : ∀ m : Fin M, 1 ≤ m.val → α m ≠ ⊤ ∧ (α m).toReal ≤ (d : ℝ) / β)
    (hα_anti : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁ ≤ m₂ → α m₂ ≤ α m₁)
    (hz_geom : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁.val < m₂.val → 2 * z m₁ ≤ z m₂)
    (S : ∀ m : Fin M, Finset (Fin ((splitStripeSpec d M hd hM z hz).numCells m)))
    (hcard : ∀ m : Fin M, 1 ≤ m.val →
      ((S m).card : ℝ) ≤
        (M : ℝ)⁻¹ * ((splitStripeSpec d M hd hM z hz).cellWidth m)⁻¹ ^
          ((d : ℝ) - (α m).toReal * β) + 1)
    (σ : ∀ m : Fin M, Fin ((splitStripeSpec d M hd hM z hz).numCells m) → Bool) (i : Fin M) :
    (splitStripeSpec d M hd hM z hz).hardBandit hβ0 hL S σ i ∈
      envClass d β L_lip cLow cHigh δ₀ D₀ (α i) := by
  refine (splitStripeSpec d M hd hM z hz).hardBandit_mem_envClass (by omega) hβ0 hβ1 hL
    (hasBoundedDensity_splitStripeSpec hd hM z hz hcLow_pos hcLow hcHigh) hδ₀ ?_ hD₀ α hα0
    hα_sub hα_anti ?_ S hcard σ i
  · rw [StripeLayout.stripeDelta_def, StripeLayout.cellWidth_def, splitStripeSpec_invWidth,
      splitStripeSpec_subdiv]
    simp only [↓reduceIte, mul_one, Nat.cast_ofNat, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact hδ₀_gap
  · intro m₁ m₂ hm₁ hlt
    rw [StripeLayout.cellWidth_def, StripeLayout.cellWidth_def, splitStripeSpec_invWidth,
      splitStripeSpec_subdiv, splitStripeSpec_invWidth, splitStripeSpec_subdiv]
    simp only [show m₁.val ≠ 0 by omega, show m₂.val ≠ 0 by omega, ↓reduceIte]
    exact inv_mul_le_of_two_mul (by omega) (hz m₁) (hz m₂) (hz_geom m₁ m₂ hm₁ hlt)

/-- Single-`α` specialization on `splitStripeSpec` for the oracle lower bound
(`Appendix A.4`). -/
theorem hardBandit_mem_envClass_oracle {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) {β L_lip cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L_lip)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ₀_gap : δ₀ < bumpConst β L_lip * (2 : ℝ) ^ (-β))
    (hD₀ : (3 : ℝ) * bumpConst β L_lip ^ (-(d : ℝ) / β) ≤ D₀)
    {α : ℝ≥0∞} (hα_top : α ≠ ⊤) (hα_le : α.toReal ≤ (d : ℝ) / β)
    (hz_geom : ∀ m₁ m₂ : Fin M, 1 ≤ m₁.val → m₁.val < m₂.val → 2 * z m₁ ≤ z m₂)
    (S : ∀ m : Fin M, Finset (Fin ((splitStripeSpec d M hd hM z hz).numCells m)))
    (hcard : ∀ m : Fin M, 1 ≤ m.val →
      ((S m).card : ℝ) ≤
        (M : ℝ)⁻¹ * ((splitStripeSpec d M hd hM z hz).cellWidth m)⁻¹ ^
          ((d : ℝ) - α.toReal * β) + 1)
    (σ : ∀ m : Fin M, Fin ((splitStripeSpec d M hd hM z hz).numCells m) → Bool) :
    (splitStripeSpec d M hd hM z hz).hardBandit hβ0 hL S σ ⟨M - 1, by omega⟩ ∈
      envClass d β L_lip cLow cHigh δ₀ D₀ α := by
  let αVec : Fin M → ℝ≥0∞ := fun m ↦ if m.val = 0 then ⊤ else α
  have hlast : αVec ⟨M - 1, by omega⟩ = α := by
    dsimp [αVec]; exact ite_eq_right_iff.mpr fun h0 : M - 1 = 0 ↦ by omega
  rw [← hlast]
  exact prop_smooth_margin hd hM z hz hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hδ₀_gap hD₀ αVec
    (by simp [αVec]) (fun m hm1 ↦ by simp [αVec, show m.val ≠ 0 by omega, hα_top, hα_le])
    (fun m₁ m₂ hm₁ _ ↦ by simp [αVec, show m₁.val ≠ 0 by omega, show m₂.val ≠ 0 by omega])
    hz_geom S (fun m hm1 ↦ by simpa [αVec, show m.val ≠ 0 by omega] using hcard m hm1)
    σ ⟨M - 1, by omega⟩

end BumpAndReward

/-! ### Proposition 1: subcritical existence & full dichotomy -/

section PropoAlpha

private theorem exists_twoStripe_instance {d : ℕ} (hd : 1 ≤ d) {β L_lip cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L_lip)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hD₀ : (2 : ℝ) * bumpConst β L_lip ^ (-(d : ℝ) / β) ≤ D₀)
    (a : ℝ≥0) (ha_le : (a : ℝ) ≤ (d : ℝ) / β) (z₀ : ℕ) (hz₀ : 1 ≤ z₀) :
    ∃ P ∈ envClass d β L_lip cLow cHigh δ₀ D₀ (a : ℝ≥0∞),
      ∃ x₁ ∈ P.covariateLaw.support, ∃ x₂ ∈ P.covariateLaw.support,
        meanReward P false x₁ < meanReward P true x₁ ∧
        meanReward P true x₂ < meanReward P false x₂ ∧
        |meanReward P true x₁ - meanReward P false x₁| =
          bumpConst β L_lip * ((2 * z₀ : ℕ) : ℝ)⁻¹ ^ β := by
  have hS_lay : ∃ S_lay : StripeLayout d 2, HasBoundedDensity S_lay.hardCovariateLaw cLow cHigh ∧
      ∀ m : Fin 2, S_lay.cellWidth m = ((2 * z₀ : ℕ) : ℝ)⁻¹ :=
    ⟨equalStripeSpec d 2 hd (by norm_num) (fun _ ↦ z₀) (fun _ ↦ hz₀),
      hasBoundedDensity_equalStripeSpec hd (by norm_num) _ _ hcLow_pos hcLow hcHigh, fun m ↦ by
        rw [StripeLayout.cellWidth_def, equalStripeSpec_invWidth, equalStripeSpec_subdiv]⟩
  rcases hS_lay with ⟨S_lay, hbdd, hw_eq⟩
  let j0 : ∀ m : Fin 2, Fin (S_lay.numCells m) := fun m ↦ ⟨0, S_lay.numCells_pos m⟩
  let S : ∀ m : Fin 2, Finset (Fin (S_lay.numCells m)) := fun m ↦ {j0 m}
  let σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool := fun m _ ↦ decide (m.val = 0)
  let P := S_lay.hardBandit hβ0 hL S σ 1
  have hDφ_pos := bumpConst_pos β hL; have hD₀_pos : 0 < D₀ := lt_of_lt_of_le (by positivity) hD₀
  have hdel_eq (m : Fin 2) :
      S_lay.stripeDelta β L_lip m = bumpConst β L_lip * ((2 * z₀ : ℕ) : ℝ)⁻¹ ^ β := by
    rw [StripeLayout.stripeDelta_def, hw_eq]
  have hmargin : HasMargin P.covariateLaw (meanReward P) (a : ℝ≥0∞) δ₀ D₀ := by
    refine S_lay.hasMargin_hardBandit_of_sum_le hβ0 hL hδ₀ hD₀_pos a S σ 1 fun δ hδ ↦ ?_
    by_cases hle : bumpConst β L_lip * ((2 * z₀ : ℕ) : ℝ)⁻¹ ^ β ≤ δ
    · have hδ_pos : 0 < δ := lt_of_lt_of_le
        (by rw [← hdel_eq 0]; exact S_lay.stripeDelta_pos β hL 0) hle
      have hw_pos : (0 : ℝ) < ((2 * z₀ : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hw_pow := StripeLayout.width_pow_d_le_bumpConst_mul hw_pos hβ0 hDφ_pos hδ_pos
        (lt_of_le_of_lt hδ.2 hδ₀.2).le ha_le hle
      calc (∑ m : Fin 2 with m ≤ 1 ∧ S_lay.stripeDelta β L_lip m ≤ δ,
            ((S m).card : ℝ) * S_lay.cellWidth m ^ d)
          ≤ ∑ m : Fin 2, ((S m).card : ℝ) * S_lay.cellWidth m ^ d :=
            Finset.sum_le_univ_sum_of_nonneg fun m ↦
              mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (S_lay.cellWidth_pos m).le _)
        _ = 2 * (((2 * z₀ : ℕ) : ℝ)⁻¹) ^ d := by
            rw [Fin.sum_univ_two]; simp only [S, Finset.card_singleton, Nat.cast_one, one_mul,
              hw_eq]; ring
        _ ≤ 2 * (bumpConst β L_lip ^ (-(d : ℝ) / β) * δ ^ (a : ℝ)) := by gcongr
        _ ≤ D₀ * δ ^ (a : ℝ) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hD₀ (Real.rpow_nonneg hδ_pos.le _)
    · push Not at hle; rw [Finset.sum_eq_zero fun m hmF ↦ by
        have hdel := (Finset.mem_filter.1 hmF).2.2; rw [hdel_eq] at hdel; linarith]
      exact mul_nonneg hD₀_pos.le (Real.rpow_nonneg hδ.1 _)
  let x₁ := S_lay.microCenter 0 (j0 0); let x₂ := S_lay.microCenter 1 (j0 1)
  have hxB (m : Fin 2) : S_lay.microCenter m (j0 m) ∈ S_lay.microBall m (j0 m) := by
    rw [StripeLayout.microBall_def, Metric.mem_closedBall, dist_self]
    linarith [S_lay.cellWidth_pos m]
  have hrew₁ : meanReward P true x₁ = 1 / 2 + S_lay.stripeDelta β L_lip 0 := by
    simp only [P, StripeLayout.meanReward_hardBandit_true]
    rw [S_lay.hardPosReward_on_microBall hβ0 L_lip S σ 1 (hxB 0)]
    simp [S, σ, (by decide : (0 : Fin 2) ≤ 1)]
  have hrew₂ : meanReward P true x₂ = 1 / 2 - S_lay.stripeDelta β L_lip 1 := by
    simp only [P, StripeLayout.meanReward_hardBandit_true]
    rw [S_lay.hardPosReward_on_microBall hβ0 L_lip S σ 1 (hxB 1)]; simp [S, σ]; ring
  have hsup (m : Fin 2) : S_lay.microCenter m (j0 m) ∈ P.covariateLaw.support := by
    rw [StripeLayout.hardBandit_covariateLaw, S_lay.support_hardCovariateLaw,
      StripeLayout.supportUnion_def]; exact Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨j0 m, hxB m⟩⟩
  refine ⟨P, mem_envClass_iff.2 ⟨hbdd, S_lay.isHolderSmooth_hardBandit hβ0 hβ1 hL S σ 1, hmargin⟩,
    x₁, hsup 0, x₂, hsup 1, ?_, ?_, ?_⟩
  · rw [hrew₁, StripeLayout.meanReward_hardBandit_false]; linarith [S_lay.stripeDelta_pos β hL 0]
  · rw [hrew₂, StripeLayout.meanReward_hardBandit_false]; linarith [S_lay.stripeDelta_pos β hL 1]
  · rw [hrew₁, StripeLayout.meanReward_hardBandit_false, add_sub_cancel_left,
      abs_of_pos (S_lay.stripeDelta_pos β hL 0), hdel_eq]

/-- **Proposition 1** (`main.tex:372–380`, subcritical case `α ≤ d / β`). -/
theorem propo_alpha_le {d : ℕ} (hd : 1 ≤ d) {β L_lip cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L_lip)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hD₀ : (2 : ℝ) * bumpConst β L_lip ^ (-(d : ℝ) / β) ≤ D₀)
    {α : ℝ≥0∞} (hα : α ≤ ENNReal.ofReal ((d : ℝ) / β)) :
    (∃ P ∈ envClass d β L_lip cLow cHigh δ₀ D₀ α,
      ∃ x₁ ∈ P.covariateLaw.support, ∃ x₂ ∈ P.covariateLaw.support,
        meanReward P false x₁ < meanReward P true x₁ ∧
        meanReward P true x₂ < meanReward P false x₂) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ P ∈ envClass d β L_lip cLow cHigh δ₀ D₀ α,
        ∃ x₁ ∈ P.covariateLaw.support, ∃ x₂ ∈ P.covariateLaw.support,
          meanReward P false x₁ < meanReward P true x₁ ∧
          meanReward P true x₂ < meanReward P false x₂ ∧
          |meanReward P true x₁ - meanReward P false x₁| < ε) := by
  have hα_top : α ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hα ENNReal.ofReal_lt_top)
  lift α to ℝ≥0 using hα_top with a
  have ha_le : (a : ℝ) ≤ (d : ℝ) / β := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hα
    rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at hle
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · obtain ⟨P, hP, x₁, hx₁, x₂, hx₂, h1, h2, _⟩ :=
      exists_twoStripe_instance hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hD₀ a ha_le 1 le_rfl
    exact ⟨P, hP, x₁, hx₁, x₂, hx₂, h1, h2⟩
  · have hDφ_pos := bumpConst_pos β hL
    let z₀ : ℕ := max 1 (Nat.floor ((bumpConst β L_lip / ε) ^ (1 / β)) + 1)
    have hz1 : 1 ≤ z₀ := le_max_left 1 _
    have htarget_lt : (bumpConst β L_lip / ε) ^ (1 / β) < (2 * z₀ : ℕ) := by
      have h1 := Nat.lt_floor_add_one ((bumpConst β L_lip / ε) ^ (1 / β))
      have h2 : (Nat.floor ((bumpConst β L_lip / ε) ^ (1 / β)) : ℝ) + 1 ≤ z₀ := by
        exact_mod_cast le_max_right 1 _
      have hz1r : (1 : ℝ) ≤ z₀ := by exact_mod_cast hz1
      push_cast; linarith
    obtain ⟨P, hP, x₁, hx₁, x₂, hx₂, h1, h2, hgap⟩ :=
      exists_twoStripe_instance hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hD₀ a ha_le z₀ hz1
    refine ⟨P, hP, x₁, hx₁, x₂, hx₂, h1, h2, ?_⟩; rw [hgap]
    have h2z_pos : (0 : ℝ) < (2 * z₀ : ℕ) := Nat.cast_pos.mpr (by omega)
    have hrpow_gt : bumpConst β L_lip / ε < ((2 * z₀ : ℕ) : ℝ) ^ β := by
      have hlt := Real.rpow_lt_rpow (by positivity) htarget_lt hβ0
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one] at hlt
    rw [Real.inv_rpow h2z_pos.le, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos h2z_pos β)]
    linarith [(div_lt_iff₀ hε).1 hrpow_gt]

/-- **Proposition 1** (`main.tex:372–380`, full interplay between `α` and `d / β`). -/
theorem propo_alpha {d : ℕ} (hd : 1 ≤ d) {β L_lip cLow cHigh δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 < L_lip)
    (hcLow_pos : 0 < cLow) (hcLow : cLow ≤ (1 / 4 : ℝ) ^ d) (hcHigh : (4 : ℝ) ^ d ≤ cHigh)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hD₀ : (2 : ℝ) * bumpConst β L_lip ^ (-(d : ℝ) / β) ≤ D₀) :
    (∀ {α : ℝ≥0∞} {P : ContextualBandit d},
      P ∈ envClass d β L_lip cLow cHigh δ₀ D₀ α →
      α ≠ ⊤ → (d : ℝ) / β < α.toReal →
      ∃ δ₀' ∈ Set.Ioo (0 : ℝ) 1,
        P ∈ envClass d β L_lip cLow cHigh δ₀' D₀ ⊤ ∧
        ∀ x ∈ P.covariateLaw.support,
          meanReward P true x = meanReward P false x ∨
            δ₀' < |meanReward P true x - meanReward P false x|) ∧
    (∀ {α : ℝ≥0∞}, α ≤ ENNReal.ofReal ((d : ℝ) / β) →
      ∃ P ∈ envClass d β L_lip cLow cHigh δ₀ D₀ α,
        ∃ x₁ ∈ P.covariateLaw.support, ∃ x₂ ∈ P.covariateLaw.support,
          meanReward P false x₁ < meanReward P true x₁ ∧
          meanReward P true x₂ < meanReward P false x₂) :=
  ⟨fun hP htop hgt ↦ propo_alpha_gt hd hP htop hgt,
    fun hle ↦ (propo_alpha_le hd hβ0 hβ1 hL hcLow_pos hcLow hcHigh hδ₀ hD₀ hle).1⟩

end PropoAlpha

/-! ### Compiling counterexamples for `## Formalization Notes` -/

section DiscrepancyCounterexamples

/-- **Discrepancy counterexample 1** (`Eq. (17)`, `main.tex:1071` bump constant): at
`d = 2, M = 2, β = 1/2`, `L = 1/2`, `D_raw = min (4^{-β} L) (1/4) = 1/4` violates
`(β, L)`-Hölder smoothness. -/
theorem exists_unrepaired_bumpConst_not_holder :
    let d : ℕ := 2
    let M : ℕ := 2
    let β : ℝ := 1 / 2
    let L : ℝ := 1 / 2
    let D_raw : ℝ := min ((4 : ℝ) ^ (-β) * L) (1 / 4)
    let S_lay := equalStripeSpec d M (by norm_num) (by norm_num) (fun _ ↦ 1) (fun _ ↦ le_rfl)
    ∃ (S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)))
      (σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool),
      let f_raw : Bool → (Fin d → ℝ) → ℝ := fun k x ↦
        if k then
          1 / 2 + ∑ m : Fin M, ∑ j ∈ S m,
            (if σ m j then (1 : ℝ) else -1) *
              (D_raw * S_lay.cellWidth m ^ β *
                bumpPhi ((S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖) ^ β)
        else 1 / 2
      D_raw = 1 / 4 ∧ ¬ IsHolderSmooth f_raw β L := by
  intro d M β L D_raw S_lay
  have hDraw : D_raw = 1 / 4 := by
    dsimp only [D_raw, β, L]
    rw [show (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num]; norm_num
  let idx0 : ∀ m : Fin M, Fin (S_lay.numCells m) := fun m ↦ (S_lay.cellMultiIdx m).symm
    (fun _ ↦ ⟨0, by rw [StripeLayout.coordCuts_def]; split_ifs <;> simp [S_lay, M]⟩)
  let S : ∀ m : Fin M, Finset (Fin (S_lay.numCells m)) := fun m ↦ {idx0 m}
  let σ : ∀ m : Fin M, Fin (S_lay.numCells m) → Bool := fun m _ ↦ decide (m.val = 0)
  refine ⟨S, σ, hDraw, fun hsm ↦ ?_⟩
  rcases (isHolderSmooth_def _ _ _).1 hsm with ⟨_, _, _, hhold⟩
  let x : Fin 2 → ℝ := ![3 / 8, 1 / 4]; let x' : Fin 2 → ℝ := ![5 / 8, 1 / 4]
  have hineq := hhold true x (mem_unitCube_iff.2 fun c ↦ by fin_cases c <;> simp [x] <;> norm_num)
    x' (mem_unitCube_iff.2 fun c ↦ by fin_cases c <;> simp [x'] <;> norm_num)
  have hw (m : Fin 2) : S_lay.cellWidth m = 1 / 2 := by
    rw [StripeLayout.cellWidth_def, equalStripeSpec_invWidth, equalStripeSpec_subdiv]
    norm_num [M]
  have hcenter (m : Fin 2) :
      S_lay.microCenter m (idx0 m) = if m = 0 then ![1 / 4, 1 / 4] else ![3 / 4, 1 / 4] := by
    ext c; rw [StripeLayout.microCenter_apply, StripeLayout.cellCoordLeft_def,
      (S_lay.cellMultiIdx m).apply_symm_apply]
    fin_cases m <;> fin_cases c <;> simp [S_lay, hw, M] <;> norm_num
  have hphi_one {u : Fin 2 → ℝ} {m : Fin 2}
      (h : ∀ c, |u c - S_lay.microCenter m (idx0 m) c| ≤ 1 / 8) :
      bumpPhi (2 * ‖u - S_lay.microCenter m (idx0 m)‖) = 1 :=
    StripeLayout.bumpPhi_eq_one_of_le_quarter (by
      have h' : ∀ c, ‖(u - S_lay.microCenter m (idx0 m)) c‖ ≤ 1 / 8 := by
        simpa [Real.norm_eq_abs] using h
      have := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)).2 h'; linarith)
  have hphi_zero {u : Fin 2 → ℝ} {m : Fin 2}
      (h : 1 / 4 ≤ |u 0 - S_lay.microCenter m (idx0 m) 0|) :
      bumpPhi (2 * ‖u - S_lay.microCenter m (idx0 m)‖) = 0 :=
    bumpPhi_of_ge_half (by
      have : (1 / 4 : ℝ) ≤ ‖u - S_lay.microCenter m (idx0 m)‖ := h.trans (by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - S_lay.microCenter m (idx0 m)) 0)
      linarith)
  have h0x := hphi_one (u := x) (m := 0) fun c ↦ by
    rw [hcenter 0]; fin_cases c <;> simp [x]; norm_num
  have h1x := hphi_zero (u := x) (m := 1) (by rw [hcenter 1]; simp [x]; norm_num)
  have h1x' := hphi_one (u := x') (m := 1) fun c ↦ by
    rw [hcenter 1]; fin_cases c <;> simp [x']; norm_num
  have h0x' := hphi_zero (u := x') (m := 0) (by rw [hcenter 0]; simp [x']; norm_num)
  have hfx_sub :
      (1 / 2 + ∑ m : Fin 2, ∑ j ∈ S m, (if σ m j then (1 : ℝ) else -1) *
        (D_raw * S_lay.cellWidth m ^ β *
          bumpPhi ((S_lay.cellWidth m)⁻¹ * ‖x - S_lay.microCenter m j‖) ^ β)) -
      (1 / 2 + ∑ m : Fin 2, ∑ j ∈ S m, (if σ m j then (1 : ℝ) else -1) *
        (D_raw * S_lay.cellWidth m ^ β *
          bumpPhi ((S_lay.cellWidth m)⁻¹ * ‖x' - S_lay.microCenter m j‖) ^ β)) =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; dsimp only [S, σ]
    simp only [Finset.sum_singleton, hDraw, hw 0, hw 1, β, one_div, inv_inv]
    norm_num at h0x h1x h1x' h0x' ⊢
    rw [h0x, h1x, h0x', h1x', Real.one_rpow, Real.zero_rpow (by norm_num)]; norm_num; ring
  have heuc_norm : ‖toEuclidean x - toEuclidean x'‖ = 1 / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, toEuclidean_apply, x, x', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show ‖(3 / 8 : ℝ) - 5 / 8‖ ^ 2 + ‖(1 / 4 : ℝ) - 1 / 4‖ ^ 2 = (1 / 4 : ℝ) ^ 2 by
      norm_num [Real.norm_eq_abs], Real.sqrt_sq (by norm_num)]
  simp only [↓reduceIte] at hineq; rw [hfx_sub, heuc_norm] at hineq
  change |(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)| ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (1 / 2 : ℝ)
    at hineq
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), abs_of_pos (by positivity)] at hineq
  have hsq : √(1 / 4 : ℝ) < √(1 / 2 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsq; linarith

private theorem equalStripe_level_one_not_hasMargin {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m) (hz0 : z ⟨0, hM⟩ = 1) {β L_lip δ₀ D₀ : ℝ}
    (hβ0 : 0 < β) (hL : 0 < L_lip)
    (S : ∀ m : Fin M, Finset (Fin ((equalStripeSpec d M hd hM z hz).numCells m)))
    (σ : ∀ m : Fin M, Fin ((equalStripeSpec d M hd hM z hz).numCells m) → Bool)
    (hne : (S ⟨0, hM⟩).Nonempty) (hle : bumpConst β L_lip * (M : ℝ) ^ (-β) ≤ δ₀) :
    ¬ HasMargin (equalStripeSpec d M hd hM z hz).hardCovariateLaw
      (meanReward ((equalStripeSpec d M hd hM z hz).hardBandit hβ0 hL S σ ⟨0, hM⟩)) ⊤ δ₀ D₀ := by
  intro hmarg; let S_lay := equalStripeSpec d M hd hM z hz
  rcases (hasMargin_def _ _ _ _ _).1 hmarg with ⟨hδ₀, _, hm⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hdel0 : S_lay.stripeDelta β L_lip ⟨0, hM⟩ = bumpConst β L_lip * (M : ℝ) ^ (-β) := by
    rw [StripeLayout.stripeDelta_def, StripeLayout.cellWidth_def, equalStripeSpec_invWidth,
      equalStripeSpec_subdiv, hz0, mul_one, Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
  have hspec := hm δ₀ ⟨hδ₀.1.le, le_rfl⟩
  rw [marginBound_top, S_lay.hardCovariateLaw_real_marginSet hβ0 hL S σ ⟨0, hM⟩ δ₀] at hspec
  have hmem : (⟨0, hM⟩ : Fin M) ∈
      Finset.univ.filter (fun m : Fin M ↦ m ≤ ⟨0, hM⟩ ∧ S_lay.stripeDelta β L_lip m ≤ δ₀) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hdel0.trans_le hle⟩
  have hpos : 0 < ∑ m : Fin M with m ≤ ⟨0, hM⟩ ∧ S_lay.stripeDelta β L_lip m ≤ δ₀,
      ((S m).card : ℝ) * S_lay.cellWidth m ^ d :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hne.card_pos)
      (pow_pos (S_lay.cellWidth_pos ⟨0, hM⟩) d))
      (Finset.single_le_sum (f := fun m : Fin M ↦ ((S m).card : ℝ) * S_lay.cellWidth m ^ d)
        (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (S_lay.cellWidth_pos m).le _)) hmem)
  linarith

/-- **Discrepancy counterexample 2** (`Proposition 6`, `main.tex:1033–1035, 1088–1090`,
`equalStripeSpec` level-`1` margin threshold). -/
theorem exists_equalStripe_level_one_not_hasMargin :
    (∀ {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (z : Fin M → ℕ) (hz : ∀ m, 1 ≤ z m)
      (_ : z ⟨0, hM⟩ = 1) {β L_lip δ₀ D₀ : ℝ} (hβ0 : 0 < β) (hL : 0 < L_lip)
      (S : ∀ m : Fin M, Finset (Fin ((equalStripeSpec d M hd hM z hz).numCells m)))
      (σ : ∀ m : Fin M, Fin ((equalStripeSpec d M hd hM z hz).numCells m) → Bool),
      (S ⟨0, hM⟩).Nonempty → bumpConst β L_lip * (M : ℝ) ^ (-β) ≤ δ₀ →
      ¬ HasMargin (equalStripeSpec d M hd hM z hz).hardCovariateLaw
        (meanReward ((equalStripeSpec d M hd hM z hz).hardBandit hβ0 hL S σ ⟨0, hM⟩)) ⊤ δ₀ D₀) ∧
    (let S_lay := equalStripeSpec 1 2 le_rfl (by norm_num) (fun _ ↦ 1) (fun _ ↦ le_rfl)
     let S : ∀ m : Fin 2, Finset (Fin (S_lay.numCells m)) :=
       fun m ↦ {⟨0, S_lay.numCells_pos m⟩}
     let σ : ∀ m : Fin 2, Fin (S_lay.numCells m) → Bool := fun _ _ ↦ true
     ∀ D₀ : ℝ,
       ¬ HasMargin S_lay.hardCovariateLaw
         (meanReward (S_lay.hardBandit (β := 1) (L_lip := 1) zero_lt_one zero_lt_one S σ 0))
         ⊤ (1 / 4) D₀) := by
  refine ⟨fun {_ _} hd hM z hz hz0 {_ _ _ _} hβ0 hL S σ hne hle ↦
      equalStripe_level_one_not_hasMargin hd hM z hz hz0 hβ0 hL S σ hne hle,
    fun D₀ ↦
      equalStripe_level_one_not_hasMargin le_rfl (by norm_num) (fun _ ↦ 1) (fun _ ↦ le_rfl)
        rfl zero_lt_one zero_lt_one _ _ (by simp) (by rw [bumpConst_def]; norm_num)⟩

end DiscrepancyCounterexamples

end Papers.arxiv_2511_03708
