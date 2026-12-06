module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Matias, Pedro Miguel Santos, and Elvira
   Zappale, "Lower semicontinuity of nonlocal $L^\infty$ energies on $SBV_0(I)$",
   arXiv:2501.02218v2 (2025-03-17), https://arxiv.org/abs/2501.02218v2. Original paper
   copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Analysis.BoundedVariation.EssentialVariation.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Piecewise Constant Functions `PC(a, b) = SBV_0(a, b)` and Jump Sets on `(a, b)`

This module formalizes `PC(a, b)` (`SBV_0(a, b)`) on a bounded open interval `(a, b) ⊆ ℝ`, right
and left approximate limits `u(r⁺)`, `u(r⁻)`, jumps `[u](r) = u(r⁺) - u(r⁻)`, minimal jump set
`S(u)`, the bridge to `HasApproxTendstoAt`, the minimal partition and telescoping jump-sum
theorems, and canonical two- and three-jump step functions with `L¹(a, b)` convergence.

## Main declarations

- `Papers.arxiv_2501_02218.HasApproxRightLim`, `Papers.arxiv_2501_02218.HasApproxLeftLim`,
  `Papers.arxiv_2501_02218.hasApproxTendstoAt_iff_left_and_right`,
  `Papers.arxiv_2501_02218.approxRightLim`, `Papers.arxiv_2501_02218.approxLeftLim`,
  `Papers.arxiv_2501_02218.approxJump`: one-sided approximate limits and jumps.
- `Papers.arxiv_2501_02218.IsPiecewiseConstantOn`,
  `Papers.arxiv_2501_02218.eq_of_ae_eq_const_Ioo`,
  `Papers.arxiv_2501_02218.IsPiecewiseConstantOn.integrableOn`,
  `Papers.arxiv_2501_02218.pcJumpSet`,
  `Papers.arxiv_2501_02218.IsPiecewiseConstantOn.hausdorffMeasure_zero_pcJumpSet_lt_top`,
  `Papers.arxiv_2501_02218.IsPiecewiseConstantOn.exists_minimal_partition`,
  `Papers.arxiv_2501_02218.IsPiecewiseConstantOn.approxLim_sub_eq_sum_pcJumpSet`,
  `Papers.arxiv_2501_02218.IsPiecewiseConstantOn.ae_notMem_pcJumpSet_and_eq_approxLim`.
- `Papers.arxiv_2501_02218.PCFun`, `Papers.arxiv_2501_02218.twoJumpStep`,
  `Papers.arxiv_2501_02218.tendsto_ofFun_twoJumpStep`, `Papers.arxiv_2501_02218.threeJumpStep`,
  `Papers.arxiv_2501_02218.tendsto_ofFun_threeJumpStep_collapse`.

## Source correspondence

- `arXiv:2501.02218v2`, Sections 1–3:
  - Eq. (1.2) and Section 2: `Papers.arxiv_2501_02218.HasApproxRightLim`,
    `Papers.arxiv_2501_02218.HasApproxLeftLim`,
    `Papers.arxiv_2501_02218.hasApproxTendstoAt_iff_left_and_right`,
    `Papers.arxiv_2501_02218.approxRightLim`, `Papers.arxiv_2501_02218.approxLeftLim`,
    `Papers.arxiv_2501_02218.approxJump`.
  - Section 2 ($\mathcal{H}^0(S(u)) < +\infty$, Definition 2.1, Eq. (2.1)):
    `Papers.arxiv_2501_02218.IsPiecewiseConstantOn`, `Papers.arxiv_2501_02218.pcJumpSet`,
    `Papers.arxiv_2501_02218.IsPiecewiseConstantOn.hausdorffMeasure_zero_pcJumpSet_lt_top`,
    `Papers.arxiv_2501_02218.IsPiecewiseConstantOn.exists_minimal_partition`,
    `Papers.arxiv_2501_02218.IsPiecewiseConstantOn.approxLim_sub_eq_sum_pcJumpSet`,
    `Papers.arxiv_2501_02218.PCFun`.
  - Section 3 (proof of Theorem 1.1): `Papers.arxiv_2501_02218.twoJumpStep`,
    `Papers.arxiv_2501_02218.tendsto_ofFun_twoJumpStep`, `Papers.arxiv_2501_02218.threeJumpStep`,
    `Papers.arxiv_2501_02218.tendsto_ofFun_threeJumpStep_collapse`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2501_02218

/-! ### 1. One-Sided Approximate Limits and Jumps -/

section ApproxLimits

/-- A function `u : ℝ → ℝ` has **approximate right limit** `L` at `r : ℝ` if for every `V ∈ 𝓝 L`,
the relative Lebesgue density of `{x > r | u x ∉ V}` in `(r, r + δ)` tends to `0` as `δ → 0⁺`. -/
def HasApproxRightLim (u : ℝ → ℝ) (r L : ℝ) : Prop :=
  ∀ V ∈ 𝓝 L, Tendsto (fun δ : ℝ ↦
    volume ({x : ℝ | u x ∉ V} ∩ Ioo r (r + δ)) / volume (Ioo r (r + δ))) (𝓝[>] 0) (𝓝 0)
theorem hasApproxRightLim_iff {u : ℝ → ℝ} {r L : ℝ} :
    HasApproxRightLim u r L ↔ ∀ V ∈ 𝓝 L, Tendsto (fun δ : ℝ ↦
      volume ({x : ℝ | u x ∉ V} ∩ Ioo r (r + δ)) / volume (Ioo r (r + δ))) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- A function `u : ℝ → ℝ` has **approximate left limit** `L` at `r : ℝ` if for every `V ∈ 𝓝 L`,
the relative Lebesgue density of `{x < r | u x ∉ V}` in `(r - δ, r)` tends to `0` as `δ → 0⁺`. -/
def HasApproxLeftLim (u : ℝ → ℝ) (r L : ℝ) : Prop :=
  ∀ V ∈ 𝓝 L, Tendsto (fun δ : ℝ ↦
    volume ({x : ℝ | u x ∉ V} ∩ Ioo (r - δ) r) / volume (Ioo (r - δ) r)) (𝓝[>] 0) (𝓝 0)
theorem hasApproxLeftLim_iff {u : ℝ → ℝ} {r L : ℝ} :
    HasApproxLeftLim u r L ↔ ∀ V ∈ 𝓝 L, Tendsto (fun δ : ℝ ↦
      volume ({x : ℝ | u x ∉ V} ∩ Ioo (r - δ) r) / volume (Ioo (r - δ) r)) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

private lemma unique_of_density_tendsto {u : ℝ → ℝ} {I : ℝ → Set ℝ} {L₁ L₂ : ℝ}
    (hvol : ∀ δ : ℝ, 0 < δ → volume (I δ) = ENNReal.ofReal δ)
    (h₁ : ∀ V ∈ 𝓝 L₁, Tendsto (fun δ ↦ volume ({x | u x ∉ V} ∩ I δ) / volume (I δ)) (𝓝[>] 0) (𝓝 0))
    (h₂ : ∀ V ∈ 𝓝 L₂,
      Tendsto (fun δ ↦ volume ({x | u x ∉ V} ∩ I δ) / volume (I δ)) (𝓝[>] 0) (𝓝 0)) :
    L₁ = L₂ := by
  by_contra hne
  obtain ⟨V₁, V₂, hV₁, hV₂, hL₁, hL₂, hdisj⟩ := t2_separation hne
  have hsum : Tendsto (fun δ ↦ volume ({x | u x ∉ V₁} ∩ I δ) / volume (I δ) +
      volume ({x | u x ∉ V₂} ∩ I δ) / volume (I δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h₁ V₁ (hV₁.mem_nhds hL₁)).add (h₂ V₂ (hV₂.mem_nhds hL₂))
  have hge : ∀ᶠ δ : ℝ in 𝓝[>] 0, (1 : ℝ≥0∞) ≤
      volume ({x | u x ∉ V₁} ∩ I δ) / volume (I δ) +
        volume ({x | u x ∉ V₂} ∩ I δ) / volume (I δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hcov : I δ ⊆ ({x | u x ∉ V₁} ∩ I δ) ∪ ({x | u x ∉ V₂} ∩ I δ) := fun x hx ↦ by
      by_cases hx₁ : u x ∈ V₁
      · exact Or.inr ⟨Disjoint.notMem_of_mem_left hdisj hx₁, hx⟩
      · exact Or.inl ⟨hx₁, hx⟩
    calc (1 : ℝ≥0∞) = volume (I δ) / volume (I δ) :=
          (ENNReal.div_self ((hvol δ hδ) ▸ (ENNReal.ofReal_pos.mpr hδ).ne')
            ((hvol δ hδ) ▸ ENNReal.ofReal_ne_top)).symm
      _ ≤ (volume ({x | u x ∉ V₁} ∩ I δ) + volume ({x | u x ∉ V₂} ∩ I δ)) / volume (I δ) := by
          gcongr; exact (measure_mono hcov).trans (measure_union_le _ _)
      _ = _ := ENNReal.add_div
  exact one_ne_zero (le_bot_iff.mp (ge_of_tendsto hsum hge))

/-- Uniqueness of approximate right limits in `ℝ`. -/
theorem HasApproxRightLim.unique {u : ℝ → ℝ} {r L₁ L₂ : ℝ}
    (h₁ : HasApproxRightLim u r L₁) (h₂ : HasApproxRightLim u r L₂) : L₁ = L₂ :=
  unique_of_density_tendsto (fun _ _ ↦ by rw [Real.volume_Ioo, add_sub_cancel_left]) h₁ h₂
/-- Uniqueness of approximate left limits in `ℝ`. -/
theorem HasApproxLeftLim.unique {u : ℝ → ℝ} {r L₁ L₂ : ℝ}
    (h₁ : HasApproxLeftLim u r L₁) (h₂ : HasApproxLeftLim u r L₂) : L₁ = L₂ :=
  unique_of_density_tendsto (fun _ _ ↦ by rw [Real.volume_Ioo, sub_sub_cancel]) h₁ h₂
private lemma congr_density_of_ae {u v : ℝ → ℝ} (I : ℝ → Set ℝ) (J : Set ℝ) {ε : ℝ}
    (hJ : MeasurableSet J) (hε : 0 < ε) (hsub : ∀ δ, δ < ε → I δ ⊆ J)
    (huv : u =ᵐ[volume.restrict J] v) (V : Set ℝ) :
    (fun δ ↦ volume ({x | u x ∉ V} ∩ I δ) / volume (I δ)) =ᶠ[𝓝[>] 0]
      (fun δ ↦ volume ({x | v x ∉ V} ∩ I δ) / volume (I δ)) := by
  have hnull : volume ({x : ℝ | u x ≠ v x} ∩ J) = 0 := by
    rw [EventuallyEq, ae_restrict_iff' hJ, ae_iff] at huv
    refine measure_mono_null (fun x hx ↦ ?_) huv; simp only [Set.mem_ofPred_eq, not_imp]
    exact ⟨hx.2, hx.1⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with δ ⟨_, hδε⟩
  have hs₁ : ({x | u x ∉ V} ∩ I δ) \ ({x | v x ∉ V} ∩ I δ) ⊆ {x | u x ≠ v x} ∩ J :=
    fun x hx ↦ ⟨fun heq ↦ hx.2 ⟨fun hv ↦ hx.1.1 (heq ▸ hv), hx.1.2⟩, hsub δ hδε hx.1.2⟩
  have hs₂ : ({x | v x ∉ V} ∩ I δ) \ ({x | u x ∉ V} ∩ I δ) ⊆ {x | u x ≠ v x} ∩ J :=
    fun x hx ↦ ⟨fun heq ↦ hx.2 ⟨fun hu ↦ hx.1.1 (heq ▸ hu), hx.1.2⟩, hsub δ hδε hx.1.2⟩
  rw [measure_congr (ae_eq_set.mpr ⟨measure_mono_null hs₁ hnull, measure_mono_null hs₂ hnull⟩)]
/-- Local almost-everywhere congruence on `(r, r + ε)` for `HasApproxRightLim`. -/
theorem HasApproxRightLim.congr_ae_Ioo {u v : ℝ → ℝ} {r L ε : ℝ} (hε : 0 < ε)
    (h : HasApproxRightLim u r L) (huv : u =ᵐ[volume.restrict (Ioo r (r + ε))] v) :
    HasApproxRightLim v r L := fun V hV ↦ (h V hV).congr' <|
  congr_density_of_ae (fun δ ↦ Ioo r (r + δ)) (Ioo r (r + ε)) isOpen_Ioo.measurableSet hε
    (fun _ hδε _ hx ↦ ⟨hx.1, hx.2.trans (by linarith)⟩) huv V
/-- Local almost-everywhere congruence on `(r - ε, r)` for `HasApproxLeftLim`. -/
theorem HasApproxLeftLim.congr_ae_Ioo {u v : ℝ → ℝ} {r L ε : ℝ} (hε : 0 < ε)
    (h : HasApproxLeftLim u r L) (huv : u =ᵐ[volume.restrict (Ioo (r - ε) r)] v) :
    HasApproxLeftLim v r L := fun V hV ↦ (h V hV).congr' <|
  congr_density_of_ae (fun δ ↦ Ioo (r - δ) r) (Ioo (r - ε) r) isOpen_Ioo.measurableSet hε
    (fun _ hδε _ hx ↦ ⟨(by linarith : r - ε < _).trans hx.1, hx.2⟩) huv V
/-- If `u = c` a.e. on `(r, r + ε)` for `ε > 0`, then `HasApproxRightLim u r c`. -/
theorem hasApproxRightLim_of_ae_eq_const {u : ℝ → ℝ} {r c ε : ℝ} (hε : 0 < ε)
    (h : ∀ᵐ x ∂volume.restrict (Ioo r (r + ε)), u x = c) : HasApproxRightLim u r c :=
  HasApproxRightLim.congr_ae_Ioo hε (fun V hV ↦ by
    simp [fun δ : ℝ ↦ eq_empty_of_forall_notMem (s := {x : ℝ | c ∉ V} ∩ Ioo r (r + δ))
      fun _ hx ↦ hx.1 (mem_of_mem_nhds hV)]) (h.mono fun _ hx ↦ hx.symm)
/-- If `u = c` a.e. on `(r - ε, r)` for `ε > 0`, then `HasApproxLeftLim u r c`. -/
theorem hasApproxLeftLim_of_ae_eq_const {u : ℝ → ℝ} {r c ε : ℝ} (hε : 0 < ε)
    (h : ∀ᵐ x ∂volume.restrict (Ioo (r - ε) r), u x = c) : HasApproxLeftLim u r c :=
  HasApproxLeftLim.congr_ae_Ioo hε (fun V hV ↦ by
    simp [fun δ : ℝ ↦ eq_empty_of_forall_notMem (s := {x : ℝ | c ∉ V} ∩ Ioo (r - δ) r)
      fun _ hx ↦ hx.1 (mem_of_mem_nhds hV)]) (h.mono fun _ hx ↦ hx.symm)

private lemma hasApproxRightLim_of_ae_Ioo {u : ℝ → ℝ} {a b c : ℝ} (r : ℝ)
    (h : ∀ᵐ x ∂volume.restrict (Ioo a b), u x = c) (har : a ≤ r) (hrb : r < b) :
    HasApproxRightLim u r c :=
  hasApproxRightLim_of_ae_eq_const (sub_pos.mpr hrb)
    (ae_mono (Measure.restrict_mono (s := Ioo r (r + (b - r))) (s' := Ioo a b)
      (fun _ hx ↦ ⟨har.trans_lt hx.1, by linarith [hx.2]⟩) le_rfl) h)
private lemma hasApproxLeftLim_of_ae_Ioo {u : ℝ → ℝ} {a b c : ℝ} (r : ℝ)
    (h : ∀ᵐ x ∂volume.restrict (Ioo a b), u x = c) (har : a < r) (hrb : r ≤ b) :
    HasApproxLeftLim u r c :=
  hasApproxLeftLim_of_ae_eq_const (sub_pos.mpr har)
    (ae_mono (Measure.restrict_mono (s := Ioo (r - (r - a)) r) (s' := Ioo a b)
      (fun _ hx ↦ ⟨by linarith [hx.1], hx.2.trans_le hrb⟩) le_rfl) h)
private lemma closedBall_density_eq_avg {A : Set ℝ} {r δ : ℝ} (hδ : 0 < δ) :
    volume (A ∩ Metric.closedBall r δ) / volume (Metric.closedBall r δ) =
      2⁻¹ * (volume (A ∩ Ioo (r - δ) r) / volume (Ioo (r - δ) r) +
        volume (A ∩ Ioo r (r + δ)) / volume (Ioo r (r + δ))) := by
  have hsub₁ : A ∩ (Ioo (r - δ) r ∪ Ioo r (r + δ)) ⊆ A ∩ Metric.closedBall r δ := by
    rw [Real.closedBall_eq_Icc]; rintro x ⟨hxA, hxE | hxE⟩
    · exact ⟨hxA, hxE.1.le, hxE.2.le.trans (by linarith)⟩
    · exact ⟨hxA, (by linarith : r - δ ≤ r).trans hxE.1.le, hxE.2.le⟩
  have hsub₂ : (A ∩ Metric.closedBall r δ) \ (A ∩ (Ioo (r - δ) r ∪ Ioo r (r + δ))) ⊆
      ({r - δ, r, r + δ} : Set ℝ) := by
    rw [Real.closedBall_eq_Icc]; rintro x ⟨⟨hxA, hx₁, hx₂⟩, hnot⟩
    by_contra hx; simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
    exact hnot ⟨hxA, (lt_or_gt_of_ne hx.2.1).imp (fun h ↦ ⟨lt_of_le_of_ne hx₁ (Ne.symm hx.1), h⟩)
      fun h ↦ ⟨h, lt_of_le_of_ne hx₂ hx.2.2⟩⟩
  have hfin_null : volume ({r - δ, r, r + δ} : Set ℝ) = 0 :=
    (((Set.finite_singleton (r + δ)).insert r).insert (r - δ)).measure_zero volume
  have hvol_eq : volume (A ∩ Metric.closedBall r δ) =
      volume (A ∩ (Ioo (r - δ) r ∪ Ioo r (r + δ))) :=
    measure_congr (ae_eq_set.mpr ⟨measure_mono_null hsub₂ hfin_null,
      by rw [sdiff_eq_empty.mpr hsub₁, measure_empty]⟩)
  have hsplit : volume (A ∩ (Ioo (r - δ) r ∪ Ioo r (r + δ))) =
      volume (A ∩ Ioo (r - δ) r) + volume (A ∩ Ioo r (r + δ)) := by
    rw [← measure_inter_add_sdiff (A ∩ (Ioo (r - δ) r ∪ Ioo r (r + δ)))
      isOpen_Ioo.measurableSet (t := Ioo (r - δ) r)]
    congr 2
    · ext x; simp only [mem_inter_iff, mem_union]; tauto
    · ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_union]
      exact ⟨fun ⟨⟨hxA, hxU⟩, hxnot⟩ ↦ ⟨hxA, hxU.resolve_left hxnot⟩,
        fun ⟨hxA, hx₂⟩ ↦ ⟨⟨hxA, Or.inr hx₂⟩, fun hx₁ ↦ hx₁.2.not_gt hx₂.1⟩⟩
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [hvol_eq, hsplit, Real.volume_closedBall, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, Real.volume_Ioo, sub_sub_cancel, Real.volume_Ioo, add_sub_cancel_left]
  simp only [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl h20) (Or.inl h2t), mul_assoc, mul_add]

/-- A function `u : ℝ → ℝ` has two-sided approximate limit `L` at `r` (`HasApproxTendstoAt u r L`)
if and only if it has both left and right approximate limits equal to `L` at `r`. -/
theorem hasApproxTendstoAt_iff_left_and_right {u : ℝ → ℝ} {r L : ℝ} :
    HasApproxTendstoAt u r L ↔ HasApproxLeftLim u r L ∧ HasApproxRightLim u r L := by
  rw [hasApproxTendstoAt_iff, hasApproxLeftLim_iff, hasApproxRightLim_iff]
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  constructor
  · intro h
    have hmul (V : Set ℝ) (hV : V ∈ 𝓝 L) : Tendsto (fun δ : ℝ ↦ 2 *
        (volume ({z : ℝ | u z ∉ V} ∩ Metric.closedBall r δ) / volume (Metric.closedBall r δ)))
        (𝓝[>] 0) (𝓝 0) := by simpa using ENNReal.Tendsto.const_mul (h V hV) (Or.inr h2t)
    refine ⟨fun V hV ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmul V hV)
        (Eventually.of_forall fun _ ↦ zero_le) ?_,
      fun V hV ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmul V hV)
        (Eventually.of_forall fun _ ↦ zero_le) ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [closedBall_density_eq_avg hδ, ← mul_assoc, ENNReal.mul_inv_cancel h20 h2t, one_mul]
      exact le_self_add
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [closedBall_density_eq_avg hδ, ← mul_assoc, ENNReal.mul_inv_cancel h20 h2t, one_mul]
      exact le_add_self
  · rintro ⟨hl, hr⟩ V hV
    have hsum : Tendsto (fun δ : ℝ ↦
        volume ({x : ℝ | u x ∉ V} ∩ Ioo (r - δ) r) / volume (Ioo (r - δ) r) +
          volume ({x : ℝ | u x ∉ V} ∩ Ioo r (r + δ)) / volume (Ioo r (r + δ)))
        (𝓝[>] 0) (𝓝 0) := by simpa using (hl V hV).add (hr V hV)
    have havg : Tendsto (fun δ : ℝ ↦ 2⁻¹ *
        (volume ({x : ℝ | u x ∉ V} ∩ Ioo (r - δ) r) / volume (Ioo (r - δ) r) +
          volume ({x : ℝ | u x ∉ V} ∩ Ioo r (r + δ)) / volume (Ioo r (r + δ))))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hsum (Or.inr (ENNReal.inv_ne_top.mpr h20))
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact (closedBall_density_eq_avg hδ).symm

/-- The approximate right limit `u(r⁺)` at `r : ℝ`, defaulting to `0` when none exists. -/
def approxRightLim (u : ℝ → ℝ) (r : ℝ) : ℝ := by
  classical exact if h : ∃ L, HasApproxRightLim u r L then h.choose else 0
theorem approxRightLim_def (u : ℝ → ℝ) (r : ℝ) :
    approxRightLim u r = @dite ℝ (∃ L, HasApproxRightLim u r L) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) := rfl
/-- Evaluation of `approxRightLim u r` when `HasApproxRightLim u r L` holds. -/
theorem HasApproxRightLim.approxRightLim_eq {u : ℝ → ℝ} {r L : ℝ}
    (h : HasApproxRightLim u r L) : approxRightLim u r = L := by
  classical have hex : ∃ L', HasApproxRightLim u r L' := ⟨L, h⟩
  simp only [approxRightLim, hex, ↓reduceDIte]; exact hex.choose_spec.unique h
private lemma dite_choose_congr {P Q : ℝ → Prop} (hPQ : ∀ L, P L ↔ Q L)
    (huniq : ∀ {L₁ L₂}, Q L₁ → Q L₂ → L₁ = L₂) :
    @dite ℝ (∃ L, P L) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) =
      @dite ℝ (∃ L, Q L) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  classical
  by_cases hP : ∃ L, P L
  · have hQ : ∃ L, Q L := ⟨hP.choose, (hPQ _).mp hP.choose_spec⟩
    simp only [hP, hQ, ↓reduceDIte]; exact huniq ((hPQ _).mp hP.choose_spec) hQ.choose_spec
  · simp [hP, show ¬ ∃ L, Q L from fun ⟨L, hL⟩ ↦ hP ⟨L, (hPQ L).mpr hL⟩]
/-- Almost-everywhere congruence on `(a, b)` for `approxRightLim` at `r ∈ (a, b)`. -/
theorem approxRightLim_congr_ae_Ioo {u v : ℝ → ℝ} {a b r : ℝ} (hr : r ∈ Ioo a b)
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) : approxRightLim u r = approxRightLim v r := by
  have huv' : u =ᵐ[volume.restrict (Ioo r (r + (b - r)))] v :=
    ae_mono (Measure.restrict_mono (s := Ioo r (r + (b - r))) (s' := Ioo a b)
      (fun _ hx ↦ ⟨hr.1.trans hx.1, by linarith [hx.2]⟩) le_rfl) huv
  exact dite_choose_congr (fun _ ↦ ⟨fun h ↦ h.congr_ae_Ioo (sub_pos.mpr hr.2) huv',
    fun h ↦ h.congr_ae_Ioo (sub_pos.mpr hr.2) huv'.symm⟩) HasApproxRightLim.unique
/-- The approximate left limit `u(r⁻)` at `r : ℝ`, defaulting to `0` when none exists. -/
def approxLeftLim (u : ℝ → ℝ) (r : ℝ) : ℝ := by
  classical exact if h : ∃ L, HasApproxLeftLim u r L then h.choose else 0
theorem approxLeftLim_def (u : ℝ → ℝ) (r : ℝ) :
    approxLeftLim u r = @dite ℝ (∃ L, HasApproxLeftLim u r L) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) := rfl
/-- Evaluation of `approxLeftLim u r` when `HasApproxLeftLim u r L` holds. -/
theorem HasApproxLeftLim.approxLeftLim_eq {u : ℝ → ℝ} {r L : ℝ}
    (h : HasApproxLeftLim u r L) : approxLeftLim u r = L := by
  classical have hex : ∃ L', HasApproxLeftLim u r L' := ⟨L, h⟩
  simp only [approxLeftLim, hex, ↓reduceDIte]; exact hex.choose_spec.unique h
/-- Almost-everywhere congruence on `(a, b)` for `approxLeftLim` at `r ∈ (a, b)`. -/
theorem approxLeftLim_congr_ae_Ioo {u v : ℝ → ℝ} {a b r : ℝ} (hr : r ∈ Ioo a b)
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) : approxLeftLim u r = approxLeftLim v r := by
  have huv' : u =ᵐ[volume.restrict (Ioo (r - (r - a)) r)] v :=
    ae_mono (Measure.restrict_mono (s := Ioo (r - (r - a)) r) (s' := Ioo a b)
      (fun _ hx ↦ ⟨by linarith [hx.1], hx.2.trans hr.2⟩) le_rfl) huv
  exact dite_choose_congr (fun _ ↦ ⟨fun h ↦ h.congr_ae_Ioo (sub_pos.mpr hr.1) huv',
    fun h ↦ h.congr_ae_Ioo (sub_pos.mpr hr.1) huv'.symm⟩) HasApproxLeftLim.unique
/-- The approximate jump `[u](r) := u(r⁺) - u(r⁻)` at `r : ℝ`. -/
def approxJump (u : ℝ → ℝ) (r : ℝ) : ℝ := approxRightLim u r - approxLeftLim u r
theorem approxJump_def (u : ℝ → ℝ) (r : ℝ) :
    approxJump u r = approxRightLim u r - approxLeftLim u r := rfl
/-- Evaluation of `approxJump u r` from explicit left and right approximate limits. -/
theorem approxJump_eq_of_hasApproxLim {u : ℝ → ℝ} {r L_l L_r : ℝ}
    (hl : HasApproxLeftLim u r L_l) (hr : HasApproxRightLim u r L_r) :
    approxJump u r = L_r - L_l := by rw [approxJump_def, hr.approxRightLim_eq, hl.approxLeftLim_eq]
/-- Almost-everywhere congruence on `(a, b)` for `approxJump` at `r ∈ (a, b)`. -/
theorem approxJump_congr_ae_Ioo {u v : ℝ → ℝ} {a b r : ℝ} (hr : r ∈ Ioo a b)
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) : approxJump u r = approxJump v r := by
  rw [approxJump_def, approxJump_def, approxRightLim_congr_ae_Ioo hr huv,
    approxLeftLim_congr_ae_Ioo hr huv]

end ApproxLimits

/-! ### 2. Piecewise Constant Functions `PC(a, b)` and Minimal Jump Set `S(u)` -/

section PiecewiseConstant

private lemma exists_fin_step {N : ℕ} (P : Fin (N + 2) → Prop) (h0 : P 0)
    (hlast : ¬ P (Fin.last (N + 1))) : ∃ i : Fin (N + 1), P i.castSucc ∧ ¬ P i.succ := by
  classical
  let S := Finset.univ.filter P
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  let k := S.max' hS
  have hkP : P k := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hk_ne : k.val ≠ N + 1 := fun heq ↦ hlast ((Fin.ext heq : k = Fin.last (N + 1)) ▸ hkP)
  let i : Fin (N + 1) := ⟨k.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk_ne⟩
  refine ⟨i, (Fin.ext rfl : i.castSucc = k) ▸ hkP, fun hsucc ↦ ?_⟩
  have hle : (i.succ : ℕ) ≤ (k : ℕ) :=
    Finset.le_max' S i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc⟩)
  change k.val + 1 ≤ k.val at hle; omega
private lemma exists_subinterval_le_lt {N : ℕ} {t : Fin (N + 2) → ℝ} {x : ℝ}
    (hx0 : t 0 ≤ x) (hxlast : x < t (Fin.last (N + 1))) :
    ∃ i : Fin (N + 1), t i.castSucc ≤ x ∧ x < t i.succ := by
  obtain ⟨i, h1, h2⟩ := exists_fin_step (fun k ↦ t k ≤ x) hx0 hxlast.not_ge
  exact ⟨i, h1, not_le.mp h2⟩
private lemma exists_subinterval_lt_le {N : ℕ} {t : Fin (N + 2) → ℝ} {x : ℝ}
    (hx0 : t 0 < x) (hxlast : x ≤ t (Fin.last (N + 1))) :
    ∃ i : Fin (N + 1), t i.castSucc < x ∧ x ≤ t i.succ := by
  obtain ⟨i, h1, h2⟩ := exists_fin_step (fun k ↦ t k < x) hx0 hxlast.not_gt
  exact ⟨i, h1, not_lt.mp h2⟩

/-- A function `u : ℝ → ℝ` is **piecewise constant on `(a, b)`** (`u ∈ PC(a, b) = SBV_0(a, b)`) if
there exist points `a = t_0 < t_1 < ⋯ < t_N < t_{N+1} = b` such that `u` is constant a.e. on
`(t_{i-1}, t_i)` for every `i = 1, ..., N + 1`. -/
def IsPiecewiseConstantOn (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (t : Fin (N + 2) → ℝ), StrictMono t ∧ t 0 = a ∧ t (Fin.last (N + 1)) = b ∧
    ∀ i : Fin (N + 1), ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ioo (t i.castSucc) (t i.succ)), u x = c
theorem isPiecewiseConstantOn_iff {a b : ℝ} {u : ℝ → ℝ} :
    IsPiecewiseConstantOn a b u ↔
      ∃ (N : ℕ) (t : Fin (N + 2) → ℝ), StrictMono t ∧ t 0 = a ∧ t (Fin.last (N + 1)) = b ∧
        ∀ i : Fin (N + 1), ∃ c : ℝ,
          ∀ᵐ x ∂volume.restrict (Ioo (t i.castSucc) (t i.succ)), u x = c := Iff.rfl

/-- `IsPiecewiseConstantOn a b u` implies `a < b`. -/
theorem IsPiecewiseConstantOn.lt {a b : ℝ} {u : ℝ → ℝ} (hu : IsPiecewiseConstantOn a b u) :
    a < b := by
  obtain ⟨_, _, ht, h0, hlast, _⟩ := hu
  exact h0 ▸ hlast ▸ ht (Fin.pos_iff_ne_zero.mpr Fin.last_pos.ne')
/-- A constant function is piecewise constant on any non-empty open interval `(a, b)`. -/
theorem isPiecewiseConstantOn_const {a b : ℝ} (hab : a < b) (c : ℝ) :
    IsPiecewiseConstantOn a b (fun _ ↦ c) :=
  ⟨0, ![a, b], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    rfl, rfl, fun _ ↦ ⟨c, Eventually.of_forall fun _ ↦ rfl⟩⟩
/-- `IsPiecewiseConstantOn a b` is invariant under almost-everywhere equality on `(a, b)`. -/
theorem isPiecewiseConstantOn_congr_ae {a b : ℝ} {u v : ℝ → ℝ}
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    IsPiecewiseConstantOn a b u ↔ IsPiecewiseConstantOn a b v := by
  suffices ∀ {f g : ℝ → ℝ}, f =ᵐ[volume.restrict (Ioo a b)] g →
      IsPiecewiseConstantOn a b f → IsPiecewiseConstantOn a b g from ⟨this huv, this huv.symm⟩
  intro f g hfg ⟨N, t, ht, h0, hlast, hc⟩; refine ⟨N, t, ht, h0, hlast, fun i ↦ ?_⟩
  obtain ⟨c, hci⟩ := hc i
  have hsub : Ioo (t i.castSucc) (t i.succ) ⊆ Ioo a b := fun _ hx ↦
    ⟨h0 ▸ (ht.monotone (Fin.zero_le _)).trans_lt hx.1,
      hx.2.trans_le (hlast ▸ ht.monotone (Fin.le_last _))⟩
  exact ⟨c, by filter_upwards [hci, ae_mono (Measure.restrict_mono hsub le_rfl) hfg] with _ hfx heq
    using heq.symm.trans hfx⟩
/-- If `u = c₁` a.e. and `u = c₂` a.e. on `(x, y)` with `x < y`, then `c₁ = c₂`. -/
theorem eq_of_ae_eq_const_Ioo {u : ℝ → ℝ} {x y c₁ c₂ : ℝ} (hxy : x < y)
    (h₁ : ∀ᵐ t ∂volume.restrict (Ioo x y), u t = c₁)
    (h₂ : ∀ᵐ t ∂volume.restrict (Ioo x y), u t = c₂) : c₁ = c₂ := by
  by_contra hne
  have hfalse : ∀ᵐ t ∂volume.restrict (Ioo x y), False := by
    filter_upwards [h₁, h₂] with t ht₁ ht₂ using hne (ht₁.symm.trans ht₂)
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ,
    Real.volume_Ioo] at hfalse
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' hfalse
/-- Every piecewise constant function on `(a, b)` is Lebesgue integrable on `(a, b)`. -/
theorem IsPiecewiseConstantOn.integrableOn {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstantOn a b u) : IntegrableOn u (Ioo a b) volume := by
  obtain ⟨N, t, ht, h0, hlast, hc⟩ := hu
  have hcov : Ioo a b \ (⋃ i : Fin (N + 1), Ioo (t i.castSucc) (t i.succ)) ⊆
      (Finset.univ.image t : Set ℝ) := by
    intro x ⟨hx, hxU⟩; simp only [mem_iUnion, not_exists] at hxU
    obtain ⟨i, hi_le, hi_lt⟩ := exists_subinterval_le_lt (h0.symm ▸ hx.1.le) (hlast.symm ▸ hx.2)
    refine hi_le.lt_or_eq.elim (fun hlt ↦ (hxU i ⟨hlt, hi_lt⟩).elim) fun heq ↦ ?_
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range]; exact ⟨i.castSucc, heq⟩
  have hnull : volume (Ioo a b \ ⋃ i : Fin (N + 1), Ioo (t i.castSucc) (t i.succ)) = 0 :=
    measure_mono_null hcov ((Finset.finite_toSet _).measure_zero volume)
  have hint_union : IntegrableOn u (⋃ i : Fin (N + 1), Ioo (t i.castSucc) (t i.succ)) volume :=
    integrableOn_finite_iUnion.mpr fun i ↦ by
      obtain ⟨c, hci⟩ := hc i
      have hlt : volume (Ioo (t i.castSucc) (t i.succ)) < ⊤ := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      exact (integrableOn_const hlt.ne).congr_fun_ae (hci.mono fun _ h ↦ h.symm)
  have hsub_u : (⋃ i : Fin (N + 1), Ioo (t i.castSucc) (t i.succ)) ⊆ Ioo a b :=
    iUnion_subset fun i _ hx ↦ ⟨h0 ▸ (ht.monotone (Fin.zero_le _)).trans_lt hx.1,
      hx.2.trans_le (hlast ▸ ht.monotone (Fin.le_last _))⟩
  exact hint_union.congr_set_ae
    (ae_eq_set.mpr ⟨hnull, by rw [sdiff_eq_empty.mpr hsub_u, measure_empty]⟩)
/-- Every interior point `r ∈ (a, b)` of `u ∈ PC(a, b)` admits left and right approximate limits. -/
theorem IsPiecewiseConstantOn.exists_approxLim {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstantOn a b u) {r : ℝ} (hr : r ∈ Ioo a b) :
    (∃ L_l, HasApproxLeftLim u r L_l) ∧ (∃ L_r, HasApproxRightLim u r L_r) := by
  obtain ⟨_, _, _, h0, hlast, hc⟩ := hu; refine ⟨?_, ?_⟩
  · obtain ⟨i, hi_lt, hi_le⟩ := exists_subinterval_lt_le (h0.symm ▸ hr.1) (hlast.symm ▸ hr.2.le)
    obtain ⟨c, hci⟩ := hc i; exact ⟨c, hasApproxLeftLim_of_ae_Ioo r hci hi_lt hi_le⟩
  · obtain ⟨i, hi_le, hi_lt⟩ := exists_subinterval_le_lt (h0.symm ▸ hr.1.le) (hlast.symm ▸ hr.2)
    obtain ⟨c, hci⟩ := hc i; exact ⟨c, hasApproxRightLim_of_ae_Ioo r hci hi_le hi_lt⟩
/-- The **jump set** `S(u) ⊆ (a, b)` of `u : ℝ → ℝ`: points `r ∈ (a, b)` with `[u](r) ≠ 0`. -/
def pcJumpSet (a b : ℝ) (u : ℝ → ℝ) : Set ℝ := {r ∈ Ioo a b | approxJump u r ≠ 0}
theorem pcJumpSet_def (a b : ℝ) (u : ℝ → ℝ) :
    pcJumpSet a b u = {r ∈ Ioo a b | approxJump u r ≠ 0} := rfl
@[simp, grind =]
theorem mem_pcJumpSet {a b r : ℝ} {u : ℝ → ℝ} :
    r ∈ pcJumpSet a b u ↔ r ∈ Ioo a b ∧ approxJump u r ≠ 0 := Iff.rfl
/-- Every point of `pcJumpSet a b u` lies in `(a, b)`. -/
theorem pcJumpSet_subset_Ioo (a b : ℝ) (u : ℝ → ℝ) : pcJumpSet a b u ⊆ Ioo a b := fun _ h ↦ h.1
/-- Almost-everywhere congruence on `(a, b)` preserves `pcJumpSet a b`. -/
theorem pcJumpSet_congr_ae {a b : ℝ} {u v : ℝ → ℝ}
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) : pcJumpSet a b u = pcJumpSet a b v := by
  ext r; simp only [mem_pcJumpSet]; exact and_congr_right fun hr ↦ by
    rw [approxJump_congr_ae_Ioo hr huv]
/-- For `u` constant a.e. on each `(t i.castSucc, t i.succ)` with `t 0 = a` and `t (N + 1) = b`,
`pcJumpSet a b u` is contained in `{t 1, ..., t N}`. -/
theorem IsPiecewiseConstantOn.pcJumpSet_subset_partition {a b : ℝ} {u : ℝ → ℝ}
    {N : ℕ} {t : Fin (N + 2) → ℝ} (h0 : t 0 = a) (hlast : t (Fin.last (N + 1)) = b)
    (hc : ∀ i : Fin (N + 1), ∃ c : ℝ,
      ∀ᵐ x ∂volume.restrict (Ioo (t i.castSucc) (t i.succ)), u x = c) :
    pcJumpSet a b u ⊆ Set.range (fun i : Fin N ↦ t i.succ.castSucc) := by
  intro r ⟨hr, hj⟩; by_contra hnot
  have hr_ne : ∀ k : Fin (N + 2), t k ≠ r := fun k hk ↦ by
    by_cases hk0 : k.val = 0
    · have hkeq : k = 0 := Fin.ext hk0; rw [hkeq, h0] at hk; exact hr.1.ne hk
    · by_cases hkl : k.val = N + 1
      · have hkeq : k = Fin.last (N + 1) := Fin.ext hkl; rw [hkeq, hlast] at hk; exact hr.2.ne' hk
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hk_lt : k.val < N + 2 := k.isLt
        let idx : Fin N := ⟨k.val - 1, by omega⟩
        have hidx : idx.succ.castSucc = k := Fin.ext (by dsimp [idx]; omega)
        exact hnot ⟨idx, (congrArg t hidx).trans hk⟩
  obtain ⟨i, hi_lt, hi_le⟩ := exists_subinterval_lt_le (h0.symm ▸ hr.1) (hlast.symm ▸ hr.2.le)
  have hr_lt : r < t i.succ := lt_of_le_of_ne hi_le (hr_ne i.succ).symm
  obtain ⟨c, hci⟩ := hc i
  rw [approxJump_eq_of_hasApproxLim (hasApproxLeftLim_of_ae_Ioo r hci hi_lt hr_lt.le)
    (hasApproxRightLim_of_ae_Ioo r hci hi_lt.le hr_lt), sub_self] at hj
  exact hj rfl
/-- The jump set `S(u)` of a piecewise constant function on `(a, b)` is finite. -/
theorem IsPiecewiseConstantOn.finite_pcJumpSet {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstantOn a b u) : (pcJumpSet a b u).Finite := by
  obtain ⟨_, _, _, h0, hlast, hc⟩ := hu
  exact (Set.finite_range _).subset (IsPiecewiseConstantOn.pcJumpSet_subset_partition h0 hlast hc)
/-- For `u ∈ PC(a, b) = SBV_0(a, b)`, the `0`-dimensional Hausdorff measure of `S(u)` is finite. -/
theorem IsPiecewiseConstantOn.hausdorffMeasure_zero_pcJumpSet_lt_top {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstantOn a b u) :
    (Measure.hausdorffMeasure 0 : Measure ℝ) (pcJumpSet a b u) < ⊤ := by
  let F := hu.finite_pcJumpSet.toFinset
  have hcov : pcJumpSet a b u ⊆ ⋃ x ∈ F, ({x} : Set ℝ) := fun x hx ↦ by
    simp only [mem_iUnion, mem_singleton_iff, exists_prop]
    exact ⟨x, hu.finite_pcJumpSet.mem_toFinset.mpr hx, rfl⟩
  refine (measure_mono hcov).trans_lt ((measure_biUnion_finset_le F _).trans_lt ?_)
  simp [Measure.hausdorffMeasure_zero_singleton]
private lemma ae_subinterval_val {N : ℕ} {t : Fin (N + 2) → ℝ} {u : ℝ → ℝ} {val : Fin (N + 1) → ℝ}
    (hval : ∀ i : Fin (N + 1), ∀ᵐ x ∂volume.restrict (Ioo (t i.castSucc) (t i.succ)), u x = val i) :
    ∀ᵐ x ∂volume, (∀ k : Fin (N + 2), x ≠ t k) ∧
      ∀ i : Fin (N + 1), x ∈ Ioo (t i.castSucc) (t i.succ) → u x = val i :=
  (ae_all_iff.mpr fun _ ↦ ae_iff.mpr (by simp [measure_singleton])).and
    (ae_all_iff.mpr fun i ↦ (ae_restrict_iff' isOpen_Ioo.measurableSet).mp (hval i))

/-- A piecewise constant function is constant a.e. on any subinterval `(c, d) ⊆ (a, b)` disjoint
from `pcJumpSet a b u`. -/
theorem IsPiecewiseConstantOn.ae_eq_const_of_disjoint_pcJumpSet {a b c d : ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstantOn a b u) (hcd : c < d) (hsub : Ioo c d ⊆ Ioo a b)
    (hdisj : Disjoint (pcJumpSet a b u) (Ioo c d)) :
    ∃ v : ℝ, ∀ᵐ x ∂volume.restrict (Ioo c d), u x = v := by
  obtain ⟨N, t, ht, h0, hlast, hc⟩ := hu
  have h_adj (j : Fin N) (hj : t j.succ.castSucc ∈ Ioo c d) (v₁ v₂ : ℝ)
      (hv₁ : ∀ᵐ x ∂volume.restrict (Ioo (t j.castSucc.castSucc) (t j.succ.castSucc)), u x = v₁)
      (hv₂ : ∀ᵐ x ∂volume.restrict (Ioo (t j.succ.castSucc) (t j.succ.succ)), u x = v₂) :
      v₁ = v₂ := by
    have hj0 : approxJump u (t j.succ.castSucc) = 0 := by
      by_contra hne; exact Disjoint.notMem_of_mem_right hdisj hj ⟨hsub hj, hne⟩
    have hl := hasApproxLeftLim_of_ae_Ioo _ hv₁ (ht (by simp [Fin.lt_def])) le_rfl
    have hr := hasApproxRightLim_of_ae_Ioo _ hv₂ le_rfl (ht (by simp [Fin.lt_def]))
    rw [approxJump_eq_of_hasApproxLim hl hr, sub_eq_zero] at hj0; exact hj0.symm
  choose val hval using hc
  obtain ⟨hac, hdb⟩ := (Ioo_subset_Ioo_iff hcd).mp hsub
  obtain ⟨i₀, hi₀_le, hc_lt⟩ :=
    exists_subinterval_le_lt (h0.symm ▸ hac) (hcd.trans_le (hlast.symm ▸ hdb))
  have hval_eq : ∀ k : ℕ, (hk : i₀.val + k < N + 1) →
      t (⟨i₀.val + k, hk⟩ : Fin (N + 1)).castSucc < d → val ⟨i₀.val + k, hk⟩ = val i₀ := by
    intro k; induction k with
    | zero => intro hk _; exact congrArg val (Fin.ext (Nat.add_zero _))
    | succ k ih =>
      intro hk hlt
      let j : Fin N := ⟨i₀.val + k, by omega⟩
      have hj_mem : t j.succ.castSucc ∈ Ioo c d :=
        ⟨hc_lt.trans_le (ht.monotone (show i₀.val + 1 ≤ i₀.val + k + 1 by omega)), hlt⟩
      have hstep := h_adj j hj_mem (val ⟨i₀.val + k, by omega⟩) (val ⟨i₀.val + (k + 1), hk⟩)
        (hval _) (hval _)
      have hlt_prev : t (⟨i₀.val + k, by omega⟩ : Fin (N + 1)).castSucc < d :=
        (ht (show (⟨i₀.val + k, by omega⟩ : Fin (N + 1)).castSucc <
          (⟨i₀.val + (k + 1), hk⟩ : Fin (N + 1)).castSucc by simp [Fin.lt_def])).trans hlt
      exact hstep.symm.trans (ih (by omega) hlt_prev)
  refine ⟨val i₀, (ae_restrict_iff' isOpen_Ioo.measurableSet).mpr ?_⟩
  filter_upwards [ae_subinterval_val hval] with x ⟨hx_ne, hx_int⟩ hx_cd
  obtain ⟨ix, hix_lt, hx_le⟩ :=
    exists_subinterval_lt_le (h0.symm ▸ (hsub hx_cd).1) (hlast.symm ▸ (hsub hx_cd).2.le)
  have hx_lt_succ : x < t ix.succ := lt_of_le_of_ne hx_le (hx_ne ix.succ)
  have hi₀_le_ix : i₀.val ≤ ix.val := by
    by_contra hnot; push Not at hnot
    exact hx_lt_succ.not_ge
      ((ht.monotone (show ix.val + 1 ≤ i₀.val by omega)).trans (hi₀_le.trans hx_cd.1.le))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi₀_le_ix
  have hix_eq : ix = ⟨i₀.val + k, hk ▸ ix.isLt⟩ := Fin.ext hk
  rw [hx_int ix ⟨hix_lt, hx_lt_succ⟩, hix_eq, hval_eq k _ (hix_eq ▸ hix_lt.trans hx_cd.2)]

private lemma exists_Ioo_disjoint_of_notMem_finite {a b r : ℝ} {F : Set ℝ}
    (hF : F.Finite) (hr : r ∈ Ioo a b) (hnot : r ∉ F) :
    ∃ δ > 0, Ioo (r - δ) (r + δ) ⊆ Ioo a b ∧ Disjoint F (Ioo (r - δ) (r + δ)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.sdiff hF.isClosed) r ⟨hr, hnot⟩
  have hIoo : Ioo (r - δ) (r + δ) ⊆ Ioo a b \ F := fun y hy ↦ hball
    (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  exact ⟨δ, hδ, hIoo.trans sdiff_subset, Set.disjoint_left.mpr fun _ hy hy' ↦ (hIoo hy').2 hy⟩

/-- Minimal-partition property of `S(u)`: if `F` is finite and `u` is a.e. constant on every open
subinterval of `(a, b)` disjoint from `F`, then `pcJumpSet a b u ⊆ F`. -/
theorem IsPiecewiseConstantOn.pcJumpSet_subset_of_ae_const {a b : ℝ} {u : ℝ → ℝ}
    {F : Set ℝ} (hF : F.Finite)
    (hconst : ∀ c d, c < d → Ioo c d ⊆ Ioo a b → Disjoint F (Ioo c d) →
      ∃ v : ℝ, ∀ᵐ x ∂volume.restrict (Ioo c d), u x = v) :
    pcJumpSet a b u ⊆ F := by
  intro r ⟨hr, hj⟩; by_contra hnot
  obtain ⟨δ, hδ, hsub, hdisj⟩ := exists_Ioo_disjoint_of_notMem_finite hF hr hnot
  obtain ⟨v, hv⟩ := hconst (r - δ) (r + δ) (by linarith) hsub hdisj
  exact hj (by rw [approxJump_eq_of_hasApproxLim (hasApproxLeftLim_of_ae_Ioo r hv (by linarith)
    (by linarith)) (hasApproxRightLim_of_ae_Ioo r hv (by linarith) (by linarith)), sub_self])

private def sortedPartition (x₁ x₂ : ℝ) (F : Finset ℝ) : Fin (F.card + 2) → ℝ := fun k ↦
  if h0 : k.val = 0 then x₁
  else if hlast : k.val = F.card + 1 then x₂
  else (F.sort (· ≤ ·))[k.val - 1]'(by rw [Finset.length_sort]; omega)
private lemma sortedPartition_spec {x₁ x₂ : ℝ} (hx₁₂ : x₁ < x₂) {F : Finset ℝ}
    (hF : (F : Set ℝ) ⊆ Ioo x₁ x₂) :
    let p := sortedPartition x₁ x₂ F
    StrictMono p ∧ p 0 = x₁ ∧ p (Fin.last (F.card + 1)) = x₂ ∧
      (∀ (k : Fin F.card) (hk : k.val < (F.sort (· ≤ ·)).length),
        p k.succ.castSucc = (F.sort (· ≤ ·))[k.val]'hk) ∧
      Set.range (fun k : Fin F.card ↦ p k.succ.castSucc) = (F : Set ℝ) ∧
      (∀ k : Fin (F.card + 1), Ioo (p k.castSucc) (p k.succ) ⊆ Ioo x₁ x₂ ∧
        Disjoint (F : Set ℝ) (Ioo (p k.castSucc) (p k.succ))) := by
  intro p
  let L := F.sort (· ≤ ·)
  have hlen : L.length = F.card := F.length_sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := F.sortedLT_sort.pairwise
  have hp_mem (idx : ℕ) (hidx : idx < L.length) : L[idx]'hidx ∈ Ioo x₁ x₂ :=
    hF ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx))
  have hp0 : p 0 = x₁ := by simp [p, sortedPartition]
  have hplast : p (Fin.last (F.card + 1)) = x₂ := by simp [p, sortedPartition]
  have hpk (k : Fin F.card) (hk : k.val < L.length) : p k.succ.castSucc = L[k.val]'hk := by
    simp [p, sortedPartition, L, k.isLt.ne]
  have hp_mono : StrictMono p := by
    rintro ⟨iv, hi⟩ ⟨jv, hj⟩ hij
    change iv < jv at hij; dsimp [p, sortedPartition]
    by_cases hi0 : iv = 0
    · subst hi0; have hj0 : jv ≠ 0 := by omega
      simp only [hj0, ↓reduceDIte]
      by_cases hjl : jv = F.card + 1 <;> simp only [hjl, ↓reduceDIte]
      · exact hx₁₂
      · exact (hp_mem (jv - 1) (by omega)).1
    · have hil : iv ≠ F.card + 1 := by omega
      have hj0 : jv ≠ 0 := by omega
      simp only [hi0, hj0, hil, ↓reduceDIte]
      by_cases hjl : jv = F.card + 1 <;> simp only [hjl, ↓reduceDIte]
      · exact (hp_mem (iv - 1) (by omega)).2
      · exact List.pairwise_iff_getElem.mp hL_lt (iv - 1) (jv - 1) (by omega) (by omega) (by omega)
  have hrange : Set.range (fun k : Fin F.card ↦ p k.succ.castSucc) = (F : Set ℝ) := by
    ext s; constructor
    · rintro ⟨k, rfl⟩; change p k.succ.castSucc ∈ (F : Set ℝ)
      have hkL : k.val < L.length := by omega
      rw [hpk k hkL]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hkL)
    · intro hs
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hs)
      exact ⟨⟨idx, hlen ▸ hidx⟩, (hpk ⟨idx, hlen ▸ hidx⟩ hidx).trans hget⟩
  refine ⟨hp_mono, hp0, hplast, hpk, hrange, fun k ↦ ⟨fun _ hx ↦
    ⟨hp0 ▸ (hp_mono.monotone (Fin.zero_le _)).trans_lt hx.1,
      hx.2.trans_le ((hp_mono.monotone (Fin.le_last _)).trans_eq hplast)⟩, ?_⟩⟩
  rw [Set.disjoint_left]; intro s hs hmem; rw [← hrange] at hs; obtain ⟨j, rfl⟩ := hs
  rcases le_or_gt j.succ.castSucc k.castSucc with hle | hgt
  · exact (hp_mono.monotone hle).not_gt hmem.1
  · exact (hp_mono.monotone (show k.val + 1 ≤ j.val + 1 by
      change k.val < j.val + 1 at hgt; omega)).not_gt hmem.2
/-- Every `u ∈ PC(a, b)` admits a canonical minimal partition `a = t 0 < t 1 < ⋯ < t (N + 1) = b`
whose interior partition points are precisely `pcJumpSet a b u`. -/
theorem IsPiecewiseConstantOn.exists_minimal_partition {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstantOn a b u) :
    ∃ (N : ℕ) (t : Fin (N + 2) → ℝ),
      StrictMono t ∧ t 0 = a ∧ t (Fin.last (N + 1)) = b ∧
      Set.range (fun i : Fin N ↦ t i.succ.castSucc) = pcJumpSet a b u ∧
      ∀ i : Fin (N + 1), ∃ c : ℝ,
        ∀ᵐ x ∂volume.restrict (Ioo (t i.castSucc) (t i.succ)), u x = c := by
  let F : Finset ℝ := hu.finite_pcJumpSet.toFinset
  have hF_eq : (F : Set ℝ) = pcJumpSet a b u := hu.finite_pcJumpSet.coe_toFinset
  obtain ⟨hp_mono, hp0, hplast, _, hrange, hsub_disj⟩ :=
    sortedPartition_spec hu.lt (hF_eq.symm ▸ pcJumpSet_subset_Ioo a b u)
  exact ⟨F.card, sortedPartition a b F, hp_mono, hp0, hplast, hF_eq ▸ hrange, fun i ↦
    hu.ae_eq_const_of_disjoint_pcJumpSet (hp_mono Fin.castSucc_lt_succ) (hsub_disj i).1
      (hF_eq ▸ (hsub_disj i).2)⟩
private lemma list_sum_map_eq_fin_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ k : Fin L.length, f L[k.val] := by
  induction L with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
private lemma fin_sum_sub {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (∑ k : Fin n, (c k.succ - c k.castSucc)) = c (Fin.last n) - c 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ c i.castSucc); simp only [Fin.castSucc_zero] at hprev
    have heq : (∑ i : Fin n, (c i.castSucc.succ - c i.castSucc.castSucc)) =
        ∑ k : Fin n, (c k.succ.castSucc - c k.castSucc.castSucc) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [Fin.castSucc_succ]
    rw [heq, hprev, Fin.succ_last]; ring

/-- Telescoping jump-sum formula for `u ∈ PC(a, b)`: for `x₁ < x₂` in `(a, b)`,
`u(x₂⁻) - u(x₁⁺) = ∑_{s ∈ S(u) ∩ (x₁, x₂)} [u](s)`. -/
theorem IsPiecewiseConstantOn.approxLim_sub_eq_sum_pcJumpSet {a b x₁ x₂ : ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstantOn a b u) (hx₁ : x₁ ∈ Ioo a b) (hx₂ : x₂ ∈ Ioo a b)
    (hx₁₂ : x₁ < x₂) :
    approxLeftLim u x₂ - approxRightLim u x₁ =
      ∑ s ∈ (hu.finite_pcJumpSet.inter_of_left (Ioo x₁ x₂)).toFinset, approxJump u s := by
  classical
  set F : Finset ℝ := (hu.finite_pcJumpSet.inter_of_left (Ioo x₁ x₂)).toFinset
  have hF_coe : (F : Set ℝ) = pcJumpSet a b u ∩ Ioo x₁ x₂ :=
    (hu.finite_pcJumpSet.inter_of_left (Ioo x₁ x₂)).coe_toFinset
  let L : List ℝ := F.sort (· ≤ ·)
  have hlen : L.length = F.card := F.length_sort (· ≤ ·)
  let p := sortedPartition x₁ x₂ F
  obtain ⟨hp_mono, hp0, hplast, hpk, _, hsub_disj⟩ :=
    sortedPartition_spec hx₁₂ (hF_coe.symm ▸ inter_subset_right)
  have hsub_const (k : Fin (F.card + 1)) : ∃ c : ℝ,
      ∀ᵐ x ∂volume.restrict (Ioo (p k.castSucc) (p k.succ)), u x = c :=
    hu.ae_eq_const_of_disjoint_pcJumpSet (hp_mono Fin.castSucc_lt_succ)
      (fun _ hx ↦ ⟨hx₁.1.trans ((hsub_disj k).1 hx).1, ((hsub_disj k).1 hx).2.trans hx₂.2⟩)
      (Set.disjoint_left.mpr fun _ hs hmem ↦
        Set.disjoint_left.mp (hsub_disj k).2 (hF_coe.symm ▸ ⟨hs, (hsub_disj k).1 hmem⟩) hmem)
  choose c hc using hsub_const
  have hp0' : p (0 : Fin (F.card + 1)).castSucc = x₁ := hp0
  have hright0 : approxRightLim u x₁ = c 0 :=
    (hasApproxRightLim_of_ae_Ioo x₁ (hc 0) hp0'.le
      (hp0' ▸ hp_mono (Fin.castSucc_lt_succ (i := 0)))).approxRightLim_eq
  have hsucc : p (Fin.last F.card).succ = x₂ := (Fin.succ_last F.card).symm ▸ hplast
  have hleftLast : approxLeftLim u x₂ = c (Fin.last F.card) :=
    (hasApproxLeftLim_of_ae_Ioo x₂ (hc (Fin.last F.card))
      (hsucc ▸ hp_mono Fin.castSucc_lt_succ) hsucc.ge).approxLeftLim_eq
  have hjump_k (k : Fin L.length) :
      approxJump u L[k.val] = c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩ := by
    let kf : Fin F.card := ⟨k.val, hlen ▸ k.isLt⟩
    have hk_eq : p kf.succ.castSucc = L[k.val] := hpk kf k.isLt
    have hk_eq' : p kf.castSucc.succ = L[k.val] :=
      (Fin.ext rfl : kf.castSucc.succ = kf.succ.castSucc) ▸ hk_eq
    exact approxJump_eq_of_hasApproxLim
      (hasApproxLeftLim_of_ae_Ioo _ (hc kf.castSucc)
        (hk_eq' ▸ hp_mono Fin.castSucc_lt_succ) hk_eq'.ge)
      (hasApproxRightLim_of_ae_Ioo _ (hc kf.succ) hk_eq.le (hk_eq ▸ hp_mono Fin.castSucc_lt_succ))
  have hsum_F : (∑ s ∈ F, approxJump u s) = ∑ k : Fin L.length, approxJump u L[k.val] := by
    rw [← F.sort_toFinset (· ≤ ·), List.sum_toFinset _ (F.sort_nodup (· ≤ ·)),
      list_sum_map_eq_fin_sum]
  rw [hleftLast, hright0, hsum_F]; simp_rw [hjump_k]
  let c' : Fin (L.length + 1) → ℝ := fun i ↦ c ⟨i.val, by omega⟩
  change c (Fin.last F.card) - c 0 = ∑ k : Fin L.length, (c' k.succ - c' k.castSucc)
  rw [fin_sum_sub c']; congr 1; exact congrArg c (Fin.ext hlen.symm)

/-- For `u ∈ PC(a, b)` and `x ∈ (a, b) \ pcJumpSet a b u`, there exists `δ > 0` with
`(x - δ, x + δ) ⊆ (a, b)` on which `u = approxRightLim u x` a.e. -/
theorem IsPiecewiseConstantOn.ae_eq_approxRightLim_nhds {a b x : ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstantOn a b u) (hx : x ∈ Ioo a b) (hnot : x ∉ pcJumpSet a b u) :
    ∃ δ > 0, Ioo (x - δ) (x + δ) ⊆ Ioo a b ∧
      ∀ᵐ y ∂volume.restrict (Ioo (x - δ) (x + δ)), u y = approxRightLim u x := by
  obtain ⟨δ, hδ, hsub, hdisj⟩ := exists_Ioo_disjoint_of_notMem_finite hu.finite_pcJumpSet hx hnot
  obtain ⟨v, hv⟩ := hu.ae_eq_const_of_disjoint_pcJumpSet (by linarith) hsub hdisj
  rw [(hasApproxRightLim_of_ae_Ioo x hv (by linarith) (by linarith)).approxRightLim_eq]
  exact ⟨δ, hδ, hsub, hv⟩
/-- For `u ∈ PC(a, b)`, at any `x ∈ (a, b) \ pcJumpSet a b u`, left and right approximate limits
agree. -/
theorem IsPiecewiseConstantOn.approxLeftLim_eq_approxRightLim_of_notMem {a b x : ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstantOn a b u) (hx : x ∈ Ioo a b) (hnot : x ∉ pcJumpSet a b u) :
    approxLeftLim u x = approxRightLim u x := by
  obtain ⟨δ, hδ, _, hv⟩ := hu.ae_eq_approxRightLim_nhds hx hnot
  exact (hasApproxLeftLim_of_ae_Ioo x hv (by linarith) (by linarith)).approxLeftLim_eq
/-- For `u ∈ PC(a, b)`, almost every `x ∈ (a, b)` lies outside `pcJumpSet a b u` and satisfies
`u x = approxRightLim u x = approxLeftLim u x`. -/
theorem IsPiecewiseConstantOn.ae_notMem_pcJumpSet_and_eq_approxLim {a b : ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseConstantOn a b u) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      x ∉ pcJumpSet a b u ∧ u x = approxRightLim u x ∧ u x = approxLeftLim u x := by
  obtain ⟨_, t, _, h0, hlast, hrange, hc⟩ := hu.exists_minimal_partition
  choose val hval using hc; rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
  filter_upwards [ae_subinterval_val hval] with x ⟨hx_ne, hx_int⟩ hx_ab
  obtain ⟨i, hi_lt, hi_le⟩ := exists_subinterval_lt_le (h0.symm ▸ hx_ab.1) (hlast.symm ▸ hx_ab.2.le)
  have hx_lt : x < t i.succ := lt_of_le_of_ne hi_le (hx_ne i.succ)
  have hx_notMem : x ∉ pcJumpSet a b u := by
    rw [← hrange]; rintro ⟨j, hj⟩; exact hx_ne j.succ.castSucc hj.symm
  have hux : u x = val i := hx_int i ⟨hi_lt, hx_lt⟩
  have hR : approxRightLim u x = val i :=
    (hasApproxRightLim_of_ae_Ioo x (hval i) hi_lt.le hx_lt).approxRightLim_eq
  have hL := hu.approxLeftLim_eq_approxRightLim_of_notMem hx_ab hx_notMem
  exact ⟨hx_notMem, hux.trans hR.symm, hux.trans (hL.trans hR).symm⟩

/-- The subspace `PC(a, b) = SBV_0(a, b)` inside `L¹(a, b)` with the induced `L¹` metric. -/
def PCFun (a b : ℝ) : Type :=
  { u : ℝ →₁[volume.restrict (Ioo a b)] ℝ // IsPiecewiseConstantOn a b (u : ℝ → ℝ) }

namespace PCFun
/-- Induced `L¹(a, b)` topology on `PCFun a b`. -/
instance instTopologicalSpace (a b : ℝ) : TopologicalSpace (PCFun a b) :=
  instTopologicalSpaceSubtype
/-- Induced `L¹(a, b)` pseudometric space structure on `PCFun a b`. -/
instance instPseudoMetricSpace (a b : ℝ) : PseudoMetricSpace (PCFun a b) :=
  Subtype.pseudoMetricSpace
/-- Induced `L¹(a, b)` metric space structure on `PCFun a b`. -/
instance instMetricSpace (a b : ℝ) : MetricSpace (PCFun a b) := Subtype.metricSpace
/-- Coerce an element of `PCFun a b` to its underlying `L¹(a, b)` equivalence class. -/
def toL1 {a b : ℝ} (u : PCFun a b) : ℝ →₁[volume.restrict (Ioo a b)] ℝ := u.1
theorem toL1_def {a b : ℝ} (u : PCFun a b) : u.toL1 = u.1 := rfl
/-- Extensionality for `PCFun a b` via almost-everywhere equality on `(a, b)`. -/
@[ext]
theorem ext {a b : ℝ} {u v : PCFun a b}
    (h : (u.toL1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] v.toL1) : u = v := Subtype.ext (Lp.ext h)
/-- Any `L¹` representative `(u.toL1 : ℝ → ℝ)` of `u : PCFun a b` lies in `PC(a, b)`. -/
theorem isPiecewiseConstantOn {a b : ℝ} (u : PCFun a b) :
    IsPiecewiseConstantOn a b (u.toL1 : ℝ → ℝ) := u.2
/-- Construct an element of `PCFun a b` from `u` satisfying `IsPiecewiseConstantOn a b u`. -/
def ofFun {a b : ℝ} (u : ℝ → ℝ) (hu : IsPiecewiseConstantOn a b u) : PCFun a b :=
  ⟨hu.integrableOn.toL1 u, (isPiecewiseConstantOn_congr_ae hu.integrableOn.coeFn_toL1).mpr hu⟩
/-- The `L¹` representative of `PCFun.ofFun u hu` agrees with `u` a.e. on `(a, b)`. -/
theorem coeFn_ofFun {a b : ℝ} (u : ℝ → ℝ) (hu : IsPiecewiseConstantOn a b u) :
    ((ofFun u hu).toL1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u := hu.integrableOn.coeFn_toL1
/-- The minimal jump set `S(u) ⊆ (a, b)` of `u ∈ PC(a, b)`. -/
def jumpSet {a b : ℝ} (u : PCFun a b) : Set ℝ := pcJumpSet a b (u.toL1 : ℝ → ℝ)
theorem jumpSet_def {a b : ℝ} (u : PCFun a b) : u.jumpSet = pcJumpSet a b (u.toL1 : ℝ → ℝ) := rfl
/-- The jump set of `PCFun.ofFun u hu` coincides with `pcJumpSet a b u`. -/
@[simp, grind =]
theorem jumpSet_ofFun {a b : ℝ} (u : ℝ → ℝ) (hu : IsPiecewiseConstantOn a b u) :
    (ofFun u hu).jumpSet = pcJumpSet a b u := pcJumpSet_congr_ae (coeFn_ofFun u hu)
/-- Finiteness of `u.jumpSet` for `u : PCFun a b`. -/
theorem finite_jumpSet {a b : ℝ} (u : PCFun a b) : u.jumpSet.Finite :=
  u.isPiecewiseConstantOn.finite_pcJumpSet
/-- The jump `[u](r)` of `u ∈ PC(a, b)` at `r : ℝ`. -/
def jump {a b : ℝ} (u : PCFun a b) (r : ℝ) : ℝ := approxJump (u.toL1 : ℝ → ℝ) r
theorem jump_def {a b : ℝ} (u : PCFun a b) (r : ℝ) :
    u.jump r = approxJump (u.toL1 : ℝ → ℝ) r := rfl
/-- On `(a, b)`, `(PCFun.ofFun u hu).jump r` agrees with `approxJump u r`. -/
theorem jump_ofFun {a b r : ℝ} {u : ℝ → ℝ} (hu : IsPiecewiseConstantOn a b u) (hr : r ∈ Ioo a b) :
    (ofFun u hu).jump r = approxJump u r := approxJump_congr_ae_Ioo hr (coeFn_ofFun u hu)
/-- Convergence in `PCFun a b` is equivalent to `L¹(a, b)` convergence of `toL1`. -/
theorem tendsto_iff_tendsto_toL1 {a b : ℝ} {u : ℕ → PCFun a b} {v : PCFun a b} :
    Tendsto u atTop (𝓝 v) ↔ Tendsto (fun n ↦ (u n).toL1) atTop (𝓝 v.toL1) := tendsto_subtype_rng
/-- For `u : PCFun a b`, a.e. `x ∈ (a, b)` lies outside `u.jumpSet` and satisfies
`(u.toL1 : ℝ → ℝ) x = approxRightLim (u.toL1 : ℝ → ℝ) x = approxLeftLim (u.toL1 : ℝ → ℝ) x`. -/
theorem ae_notMem_jumpSet_and_eq_approxLim {a b : ℝ} (u : PCFun a b) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      x ∉ u.jumpSet ∧ (u.toL1 : ℝ → ℝ) x = approxRightLim (u.toL1 : ℝ → ℝ) x ∧
        (u.toL1 : ℝ → ℝ) x = approxLeftLim (u.toL1 : ℝ → ℝ) x :=
  u.isPiecewiseConstantOn.ae_notMem_pcJumpSet_and_eq_approxLim
end PCFun

end PiecewiseConstant

/-! ### 3. Canonical Two-Jump and Three-Jump Step Functions in `PC(a, b)` -/

section CanonicalStepFunctions

private lemma ae_eq_of_forall_Ioo {a b : ℝ} (c : ℝ) {u : ℝ → ℝ} (h : ∀ x ∈ Ioo a b, u x = c) :
    ∃ v : ℝ, ∀ᵐ x ∂volume.restrict (Ioo a b), u x = v :=
  ⟨c, (ae_restrict_iff' isOpen_Ioo.measurableSet).mpr (Eventually.of_forall h)⟩
private lemma approxJump_of_forall_Ioo {u : ℝ → ℝ} {a r b : ℝ} (c₁ c₂ : ℝ) (har : a < r)
    (hrb : r < b) (hL : ∀ x ∈ Ioo a r, u x = c₁) (hR : ∀ x ∈ Ioo r b, u x = c₂) :
    approxJump u r = c₂ - c₁ :=
  approxJump_eq_of_hasApproxLim
    (hasApproxLeftLim_of_ae_Ioo r
      ((ae_restrict_iff' isOpen_Ioo.measurableSet).mpr (Eventually.of_forall hL)) har le_rfl)
    (hasApproxRightLim_of_ae_Ioo r
      ((ae_restrict_iff' isOpen_Ioo.measurableSet).mpr (Eventually.of_forall hR)) le_rfl hrb)
private lemma tendsto_ofFun_of_lintegral_edist_le {a b : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, IsPiecewiseConstantOn a b (f n)) (hg : IsPiecewiseConstantOn a b g)
    {B : ℕ → ℝ≥0∞} (hB : Tendsto B atTop (𝓝 0))
    (hle : ∀ n, (∫⁻ x, edist (f n x) (g x) ∂volume.restrict (Ioo a b)) ≤ B n) :
    Tendsto (fun n ↦ PCFun.ofFun (f n) (hf n)) atTop (𝓝 (PCFun.ofFun g hg)) := by
  rw [PCFun.tendsto_iff_tendsto_toL1]
  have hed : Tendsto (fun n ↦ edist ((PCFun.ofFun (f n) (hf n)).toL1) ((PCFun.ofFun g hg).toL1))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
    let h₁ : Integrable (f n) (volume.restrict (Ioo a b)) := (hf n).integrableOn
    let h₂ : Integrable g (volume.restrict (Ioo a b)) := hg.integrableOn
    change edist (h₁.toL1 _) (h₂.toL1 _) ≤ B n; rw [Integrable.edist_toL1_toL1]; exact hle n
  exact EMetric.tendsto_nhds.mpr fun ε hε ↦ hed (Iio_mem_nhds hε)

/-- Two-jump step function on `ℝ` (`t₀ < t₁`): equal to `z` on `(-∞, t₀]`, `z + w` on `(t₀, t₁]`,
and `z + w + v` on `(t₁, ∞)`. -/
def twoJumpStep (z w v t₀ t₁ t : ℝ) : ℝ :=
  if t ≤ t₀ then z else if t ≤ t₁ then z + w else z + w + v
theorem twoJumpStep_def (z w v t₀ t₁ t : ℝ) :
    twoJumpStep z w v t₀ t₁ t = if t ≤ t₀ then z else if t ≤ t₁ then z + w else z + w + v := rfl
private lemma twoJumpStep_partition {a b t₀ t₁ : ℝ} (z w v : ℝ)
    (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ < b) :
    StrictMono ![a, t₀, t₁, b] ∧
      ∀ i : Fin 3, ∃ c : ℝ,
        ∀ᵐ x ∂volume.restrict (Ioo (![a, t₀, t₁, b] i.castSucc) (![a, t₀, t₁, b] i.succ)),
          twoJumpStep z w v t₀ t₁ x = c := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> linarith, fun i ↦ ?_⟩
  fin_cases i
  · exact ae_eq_of_forall_Ioo z fun x hx ↦ by dsimp at hx; simp [twoJumpStep_def, hx.2.le]
  · exact ae_eq_of_forall_Ioo (z + w) fun x hx ↦ by
      dsimp at hx; simp [twoJumpStep_def, not_le.mpr hx.1, hx.2.le]
  · exact ae_eq_of_forall_Ioo (z + w + v) fun x hx ↦ by
      dsimp at hx; simp [twoJumpStep_def, not_le.mpr (ht₀₁.trans hx.1), not_le.mpr hx.1]

/-- `twoJumpStep z w v t₀ t₁` is piecewise constant on `(a, b)` whenever `a < t₀ < t₁ < b`. -/
theorem isPiecewiseConstantOn_twoJumpStep {a b t₀ t₁ : ℝ} (z w v : ℝ)
    (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ < b) :
    IsPiecewiseConstantOn a b (twoJumpStep z w v t₀ t₁) :=
  let ⟨hmono, hconst⟩ := twoJumpStep_partition z w v ht₀ ht₀₁ ht₁
  ⟨2, ![a, t₀, t₁, b], hmono, rfl, rfl, hconst⟩
/-- The approximate jump of `twoJumpStep z w v t₀ t₁` at `t₀` equals `w` when `t₀ < t₁`. -/
theorem approxJump_twoJumpStep_left {t₀ t₁ : ℝ} (z w v : ℝ) (ht₀₁ : t₀ < t₁) :
    approxJump (twoJumpStep z w v t₀ t₁) t₀ = w := by
  rw [approxJump_of_forall_Ioo (a := t₀ - 1) (b := t₁) z (z + w) (by linarith) ht₀₁
    (fun x hx ↦ by simp [twoJumpStep_def, hx.2.le])
    (fun x hx ↦ by simp [twoJumpStep_def, not_le.mpr hx.1, hx.2.le])]; ring
/-- The approximate jump of `twoJumpStep z w v t₀ t₁` at `t₁` equals `v` when `t₀ < t₁`. -/
theorem approxJump_twoJumpStep_right {t₀ t₁ : ℝ} (z w v : ℝ) (ht₀₁ : t₀ < t₁) :
    approxJump (twoJumpStep z w v t₀ t₁) t₁ = v := by
  rw [approxJump_of_forall_Ioo (a := t₀) (b := t₁ + 1) (z + w) (z + w + v) ht₀₁ (by linarith)
    (fun x hx ↦ by simp [twoJumpStep_def, not_le.mpr hx.1, hx.2.le])
    (fun x hx ↦ by simp [twoJumpStep_def, not_le.mpr (ht₀₁.trans hx.1), not_le.mpr hx.1])]; ring
/-- Jump set of `twoJumpStep z w v t₀ t₁` on `(a, b)` for `w, v ≠ 0` and `a < t₀ < t₁ < b`. -/
theorem pcJumpSet_twoJumpStep {a b t₀ t₁ : ℝ} (z : ℝ) {w v : ℝ} (hw : w ≠ 0) (hv : v ≠ 0)
    (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ < b) :
    pcJumpSet a b (twoJumpStep z w v t₀ t₁) = {t₀, t₁} := by
  obtain ⟨_, hconst⟩ := twoJumpStep_partition z w v ht₀ ht₀₁ ht₁
  ext r; constructor
  · intro hr
    obtain ⟨i, hi⟩ := IsPiecewiseConstantOn.pcJumpSet_subset_partition rfl rfl hconst hr
    fin_cases i <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨⟨ht₀, ht₀₁.trans ht₁⟩, by rwa [approxJump_twoJumpStep_left z w v ht₀₁]⟩
    · exact ⟨⟨ht₀.trans ht₀₁, ht₁⟩, by rwa [approxJump_twoJumpStep_right z w v ht₀₁]⟩

/-- `L¹(a, b)` convergence of two-jump step functions as `(w_n, v_n) → (w, v)`. -/
theorem tendsto_ofFun_twoJumpStep {a b t₀ t₁ w v : ℝ} {wn vn : ℕ → ℝ} (z : ℝ)
    (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ < b)
    (hw : Tendsto wn atTop (𝓝 w)) (hv : Tendsto vn atTop (𝓝 v)) :
    Tendsto (fun n ↦ PCFun.ofFun (twoJumpStep z (wn n) (vn n) t₀ t₁)
        (isPiecewiseConstantOn_twoJumpStep z (wn n) (vn n) ht₀ ht₀₁ ht₁))
      atTop (𝓝 (PCFun.ofFun (twoJumpStep z w v t₀ t₁)
        (isPiecewiseConstantOn_twoJumpStep z w v ht₀ ht₀₁ ht₁))) := by
  have hp_edist (n : ℕ) (x : ℝ) :
      edist (twoJumpStep z (wn n) (vn n) t₀ t₁ x) (twoJumpStep z w v t₀ t₁ x) ≤
        edist (wn n) w + edist (vn n) v := by
    rw [twoJumpStep_def, twoJumpStep_def]; split_ifs
    · simp
    · rw [edist_dist, edist_dist, dist_add_left]; exact le_self_add
    · calc edist (z + wn n + vn n) (z + w + v)
          ≤ edist (z + wn n + vn n) (z + w + vn n) + edist (z + w + vn n) (z + w + v) :=
            edist_triangle _ _ _
        _ = edist (wn n) w + edist (vn n) v := by
            simp only [edist_dist, dist_add_right, dist_add_left]
  have hadd : Tendsto (fun n ↦ edist (wn n) w + edist (vn n) v) atTop (𝓝 0) := by
    have hlim_w : Tendsto (fun n ↦ edist (wn n) w) atTop (𝓝 0) := by
      simpa [edist_dist] using ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hw)
    have hlim_v : Tendsto (fun n ↦ edist (vn n) v) atTop (𝓝 0) := by
      simpa [edist_dist] using ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hv)
    simpa using hlim_w.add hlim_v
  have hsum : Tendsto (fun n ↦ (edist (wn n) w + edist (vn n) v) * ENNReal.ofReal (b - a))
      atTop (𝓝 0) := by simpa using ENNReal.Tendsto.mul_const hadd (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_ofFun_of_lintegral_edist_le _ _ hsum fun n ↦
    (lintegral_mono (hp_edist n)).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]

/-- Three-jump step function on `ℝ` (`t₀ < t₁ < t₂`): equal to `z` on `(-∞, t₀]`, `z + y` on
`(t₀, t₁]`, `z + y + w₁` on `(t₁, t₂]`, and `z + y + w₁ + w₂` on `(t₂, ∞)`. -/
def threeJumpStep (z y w₁ w₂ t₀ t₁ t₂ t : ℝ) : ℝ :=
  if t ≤ t₀ then z else if t ≤ t₁ then z + y else if t ≤ t₂ then z + y + w₁ else z + y + w₁ + w₂
theorem threeJumpStep_def (z y w₁ w₂ t₀ t₁ t₂ t : ℝ) :
    threeJumpStep z y w₁ w₂ t₀ t₁ t₂ t =
      if t ≤ t₀ then z else if t ≤ t₁ then z + y
      else if t ≤ t₂ then z + y + w₁ else z + y + w₁ + w₂ := rfl
private lemma threeJumpStep_partition {a b t₀ t₁ t₂ : ℝ} (z y w₁ w₂ : ℝ)
    (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < b) :
    StrictMono ![a, t₀, t₁, t₂, b] ∧
      ∀ i : Fin 4, ∃ c : ℝ,
        ∀ᵐ x ∂volume.restrict (Ioo (![a, t₀, t₁, t₂, b] i.castSucc) (![a, t₀, t₁, t₂, b] i.succ)),
          threeJumpStep z y w₁ w₂ t₀ t₁ t₂ x = c := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> linarith, fun i ↦ ?_⟩
  fin_cases i
  · exact ae_eq_of_forall_Ioo z fun x hx ↦ by dsimp at hx; simp [threeJumpStep_def, hx.2.le]
  · exact ae_eq_of_forall_Ioo (z + y) fun x hx ↦ by
      dsimp at hx; simp [threeJumpStep_def, not_le.mpr hx.1, hx.2.le]
  · exact ae_eq_of_forall_Ioo (z + y + w₁) fun x hx ↦ by
      dsimp at hx; simp [threeJumpStep_def, not_le.mpr (ht₀₁.trans hx.1), not_le.mpr hx.1, hx.2.le]
  · exact ae_eq_of_forall_Ioo (z + y + w₁ + w₂) fun x hx ↦ by
      dsimp at hx; simp [threeJumpStep_def, not_le.mpr ((ht₀₁.trans ht₁₂).trans hx.1),
        not_le.mpr (ht₁₂.trans hx.1), not_le.mpr hx.1]
/-- `threeJumpStep z y w₁ w₂ t₀ t₁ t₂` lies in `PC(a, b)` when `a < t₀ < t₁ < t₂ < b`. -/
theorem isPiecewiseConstantOn_threeJumpStep {a b t₀ t₁ t₂ : ℝ} (z y w₁ w₂ : ℝ)
    (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < b) :
    IsPiecewiseConstantOn a b (threeJumpStep z y w₁ w₂ t₀ t₁ t₂) :=
  let ⟨hmono, hconst⟩ := threeJumpStep_partition z y w₁ w₂ ht₀ ht₀₁ ht₁₂ ht₂
  ⟨3, ![a, t₀, t₁, t₂, b], hmono, rfl, rfl, hconst⟩
/-- The approximate jump of `threeJumpStep z y w₁ w₂ t₀ t₁ t₂` at `t₀` equals `y` when `t₀ < t₁`. -/
theorem approxJump_threeJumpStep_0 {t₀ t₁ t₂ : ℝ} (z y w₁ w₂ : ℝ) (ht₀₁ : t₀ < t₁) :
    approxJump (threeJumpStep z y w₁ w₂ t₀ t₁ t₂) t₀ = y := by
  rw [approxJump_of_forall_Ioo (a := t₀ - 1) (b := t₁) z (z + y) (by linarith) ht₀₁
    (fun x hx ↦ by simp [threeJumpStep_def, hx.2.le])
    (fun x hx ↦ by simp [threeJumpStep_def, not_le.mpr hx.1, hx.2.le])]; ring
/-- Approximate jump of `threeJumpStep z y w₁ w₂ t₀ t₁ t₂` at `t₁` equals `w₁` (`t₀ < t₁ < t₂`). -/
theorem approxJump_threeJumpStep_1 {t₀ t₁ t₂ : ℝ} (z y w₁ w₂ : ℝ)
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) : approxJump (threeJumpStep z y w₁ w₂ t₀ t₁ t₂) t₁ = w₁ := by
  rw [approxJump_congr_ae_Ioo (v := twoJumpStep (z + y) w₁ w₂ t₁ t₂) (a := t₀) (b := t₂)
    ⟨ht₀₁, ht₁₂⟩ ((ae_restrict_iff' isOpen_Ioo.measurableSet).mpr (Eventually.of_forall fun x hx ↦
      by simp [threeJumpStep_def, twoJumpStep_def, not_le.mpr hx.1, add_assoc])),
    approxJump_twoJumpStep_left (z + y) w₁ w₂ ht₁₂]
/-- Approximate jump of `threeJumpStep z y w₁ w₂ t₀ t₁ t₂` at `t₂` equals `w₂` (`t₀ < t₁ < t₂`). -/
theorem approxJump_threeJumpStep_2 {t₀ t₁ t₂ : ℝ} (z y w₁ w₂ : ℝ)
    (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) : approxJump (threeJumpStep z y w₁ w₂ t₀ t₁ t₂) t₂ = w₂ := by
  rw [approxJump_congr_ae_Ioo (v := twoJumpStep (z + y) w₁ w₂ t₁ t₂) (a := t₀) (b := t₂ + 1)
    ⟨ht₀₁.trans ht₁₂, by linarith⟩ ((ae_restrict_iff' isOpen_Ioo.measurableSet).mpr
      (Eventually.of_forall fun x hx ↦
        by simp [threeJumpStep_def, twoJumpStep_def, not_le.mpr hx.1, add_assoc])),
    approxJump_twoJumpStep_right (z + y) w₁ w₂ ht₁₂]
/-- Jump set of `threeJumpStep z y w₁ w₂ t₀ t₁ t₂` on `(a, b)` for `y, w₁, w₂ ≠ 0` and
`a < t₀ < t₁ < t₂ < b`. -/
theorem pcJumpSet_threeJumpStep {a b t₀ t₁ t₂ : ℝ} (z : ℝ) {y w₁ w₂ : ℝ}
    (hy : y ≠ 0) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ < b) :
    pcJumpSet a b (threeJumpStep z y w₁ w₂ t₀ t₁ t₂) = {t₀, t₁, t₂} := by
  obtain ⟨_, hconst⟩ := threeJumpStep_partition z y w₁ w₂ ht₀ ht₀₁ ht₁₂ ht₂
  ext r; constructor
  · intro hr
    obtain ⟨i, hi⟩ := IsPiecewiseConstantOn.pcJumpSet_subset_partition rfl rfl hconst hr
    fin_cases i <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨ht₀, (ht₀₁.trans ht₁₂).trans ht₂⟩, by rwa [approxJump_threeJumpStep_0 z y w₁ w₂ ht₀₁]⟩
    · exact ⟨⟨ht₀.trans ht₀₁, ht₁₂.trans ht₂⟩,
        by rwa [approxJump_threeJumpStep_1 z y w₁ w₂ ht₀₁ ht₁₂]⟩
    · exact ⟨⟨(ht₀.trans ht₀₁).trans ht₁₂, ht₂⟩,
        by rwa [approxJump_threeJumpStep_2 z y w₁ w₂ ht₀₁ ht₁₂]⟩
/-- `L¹(a, b)` convergence of `threeJumpStep z y w₁ w₂ t₀ t₁ (t₁ + δ n)` to the collapsed two-jump
step function `twoJumpStep z y (w₁ + w₂) t₀ t₁` as `δ n → 0⁺`. -/
theorem tendsto_ofFun_threeJumpStep_collapse {a b t₀ t₁ : ℝ} {δ : ℕ → ℝ}
    (z y w₁ w₂ : ℝ) (ht₀ : a < t₀) (ht₀₁ : t₀ < t₁)
    (hδ_pos : ∀ n, 0 < δ n) (hδ_lt : ∀ n, t₁ + δ n < b) (hδ_lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n ↦ PCFun.ofFun (threeJumpStep z y w₁ w₂ t₀ t₁ (t₁ + δ n))
        (isPiecewiseConstantOn_threeJumpStep z y w₁ w₂ ht₀ ht₀₁
          (lt_add_of_pos_right t₁ (hδ_pos n)) (hδ_lt n)))
      atTop (𝓝 (PCFun.ofFun (twoJumpStep z y (w₁ + w₂) t₀ t₁)
        (isPiecewiseConstantOn_twoJumpStep z y (w₁ + w₂) ht₀ ht₀₁
          ((lt_add_of_pos_right t₁ (hδ_pos 0)).trans (hδ_lt 0))))) := by
  have hp_edist (n : ℕ) (x : ℝ) :
      edist (threeJumpStep z y w₁ w₂ t₀ t₁ (t₁ + δ n) x) (twoJumpStep z y (w₁ + w₂) t₀ t₁ x) ≤
        (Ioc t₁ (t₁ + δ n)).indicator (fun _ ↦ ‖w₂‖ₑ) x := by
    rw [threeJumpStep_def, twoJumpStep_def]; split_ifs with hx₀ hx₁ hx₂
    · simp
    · simp
    · rw [indicator_of_mem (s := Ioc t₁ (t₁ + δ n)) ⟨not_le.mp hx₁, hx₂⟩, eDist_eq_eNorm_sub,
        show z + y + w₁ - (z + y + (w₁ + w₂)) = -w₂ by ring, eNorm_neg]
    · simp [indicator_of_notMem (fun h : x ∈ Ioc t₁ (t₁ + δ n) ↦ hx₂ h.2), add_assoc]
  have hof : Tendsto (fun n ↦ ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hδ_lim
  have hprod : Tendsto (fun n ↦ ‖w₂‖ₑ * ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hof (Or.inr eNorm_ne_top)
  refine tendsto_ofFun_of_lintegral_edist_le _ _ hprod fun n ↦
    ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono (hp_edist n))).trans_eq
      ?_
  rw [lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioc, add_sub_cancel_left]
end CanonicalStepFunctions
end Papers.arxiv_2501_02218
end
