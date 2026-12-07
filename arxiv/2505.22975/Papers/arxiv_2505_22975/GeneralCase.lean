module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Goldstein, Piotr Hajłasz,
   "$C^2$-Lusin approximation of convex functions: one variable case",
   arXiv:2505.22975 (v2), https://arxiv.org/abs/2505.22975v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.C11Lusin
public import PaperLib.Analysis.Real.OpenInterval
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.Analysis.Convex.SmoothExtension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_22975.GluingAndEstimates
import Papers.arxiv_2505_22975.SpecialCase
import TauCeti.Analysis.Calculus.Rademacher

/-!
# General One-Dimensional $C^2$-Lusin Approximation and Obstruction Conjecture

This module formalizes the main one-dimensional convex $C^2$-Lusin and weighted-uniform
approximation theorem on arbitrary extended-real open intervals `Real.eIoo a b ⊆ ℝ`
(`-∞ ≤ a < b ≤ ∞`), its subtype-domain and open-convex variants, the compact-interval boundary
continuity remark, and the higher-dimensional obstruction conjecture together with its `n = 1`
sharpness proof.

## Main declarations

* `theoremT3`, `theoremT3_subtype`, `theoremT3_of_isOpen_convex`: general one-dimensional convex
  $C^2$-Lusin and weighted-uniform approximation in unbundled, subtype-domain, and open-convex
  forms, proved via `lemmaT9_perfect`, `lemmaT11`, and `lemmaT10_pointwise`.
* `theoremT3_continuousOn_Icc`, `theoremT3_continuousOn_Icc_const`: boundary continuity and
  endpoint-matching $C^2$ convex Lusin approximation on compact intervals `[a, b]` for arbitrary
  continuous positive gauges and constant uniform bounds.
* `higherDimC2LusinConjecture_iff`, `not_c2LusinBallObstruction_one`,
  `exists_c2LusinObstruction_of_conjecture`: characterization of
  `Convex.C2LusinBallObstructionConjecture`, unconditional proof that no obstruction holds on the
  one-dimensional unit ball (`n = 1` sharpness), and conditional obstruction extraction for `n ≥ 2`.
* `theoremT3_nonvacuity`, `theoremT3_subtype_nonvacuity`, `theoremT3_continuousOn_Icc_nonvacuity`:
  non-vacuity instantiations on non-differentiable convex functions.

## Source correspondence

Corresponds to `GHN_v3_May_2025.tex` (Section 1, Introduction):
* `\label{T3}`: `theoremT3`, `theoremT3_subtype`, `theoremT3_of_isOpen_convex`.
* Boundary continuity remark (lines 275–276): `theoremT3_continuousOn_Icc`,
  `theoremT3_continuousOn_Icc_const`.
* Conjecture 1.4 (Section 1): `Convex.C2LusinBallObstructionConjecture`,
  `higherDimC2LusinConjecture_iff`, `not_c2LusinBallObstruction_one`,
  `exists_c2LusinObstruction_of_conjecture`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2505_22975

/-! ### 1. Main Approximation Theorem -/

private lemma tsum_int_ofReal_one_div_four :
    (∑' j : ℤ, ENNReal.ofReal ((1 / 4 : ℝ) ^ j.natAbs)) ≤ 3 := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun j ↦ by cases j <;> rfl }
  have hs1 : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs2 : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) := (summable_nat_add_iff 1).mpr hs1
  have h1 : (∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) = ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs1,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1; norm_num
  have h2 : (∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + 1))) ≤ ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs2]
    exact ENNReal.ofReal_le_ofReal <| (hs2.tsum_le_tsum
      (fun n ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hs1).trans_eq
      (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  calc (∑' j : ℤ, ENNReal.ofReal ((1 / 4 : ℝ) ^ j.natAbs))
      = (∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) +
          (∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + 1))) := by
        rw [← e.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
        simp [e]
    _ ≤ ENNReal.ofReal (4 / 3) + ENNReal.ofReal (4 / 3) := add_le_add (le_of_eq h1) h2
    _ = ENNReal.ofReal (4 / 3 + 4 / 3) := (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
    _ ≤ 3 := by norm_num

private lemma deriv_differentiableWithinAt_of_eventuallyEq {g F : ℝ → ℝ} {U : Set ℝ} {x : ℝ}
    (hF_diff : DifferentiableAt ℝ (deriv F) x) (hEq : g =ᶠ[𝓝 x] F) :
    DifferentiableWithinAt ℝ (deriv g) U x :=
  (hF_diff.congr_of_eventuallyEq hEq.deriv).differentiableWithinAt

private lemma deriv2_nonneg_of_eventuallyEq {g F : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (hxS : x ∈ S) (hS_open : IsOpen S) (hF_diff : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hF_conv : ConvexOn ℝ S F) (hEq : g =ᶠ[𝓝 x] F) :
    0 ≤ deriv (deriv g) x := by
  rw [hEq.deriv.deriv.eq_of_nhds, ← derivWithin_of_isOpen hS_open hxS]
  exact (hF_conv.monotoneOn_deriv hF_diff).derivWithin_nonneg

private lemma piecewise_bridge_convexOn {s₀ β₀ γ₀ s₁ : ℝ}
    (hs0β : s₀ < β₀) (hβγ : β₀ < γ₀) (hγs1 : γ₀ < s₁)
    {U : Set ℝ} (hsub : Set.Icc s₀ s₁ ⊆ U) {f gL gR : ℝ → ℝ} (hf : ConvexOn ℝ U f)
    (hgL_cd : ContDiff ℝ 2 gL) (hgL_conv : ConvexOn ℝ Set.univ gL)
    (hgL_eq : gL β₀ = f β₀) (hgL_deriv : deriv gL β₀ = deriv f β₀)
    (hf_diffL : DifferentiableAt ℝ f β₀)
    (hgR_cd : ContDiff ℝ 2 gR) (hgR_conv : ConvexOn ℝ Set.univ gR)
    (hgR_eq : gR γ₀ = f γ₀) (hgR_deriv : deriv gR γ₀ = deriv f γ₀)
    (hf_diffR : DifferentiableAt ℝ f γ₀) :
    let φ : ℝ → ℝ := fun x ↦ if x ≤ β₀ then gL x else if x < γ₀ then f x else gR x
    ConvexOn ℝ (Set.Icc s₀ s₁) φ ∧ Set.EqOn φ gL (Set.Icc s₀ β₀) ∧
      Set.EqOn φ gR (Set.Icc γ₀ s₁) := by
  intro φ
  have hβ_U : β₀ ∈ U := hsub ⟨hs0β.le, hβγ.le.trans hγs1.le⟩
  have hγ_U : γ₀ ∈ U := hsub ⟨(hs0β.trans hβγ).le, hγs1.le⟩
  have hφ_L : Set.EqOn φ gL (Set.Icc s₀ β₀) := fun x hx ↦ by
    change (if x ≤ β₀ then gL x else if x < γ₀ then f x else gR x) = gL x
    exact ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h
  have hφ_M : Set.EqOn φ f (Set.Icc β₀ γ₀) := fun x hx ↦ by
    dsimp [φ]; split_ifs with h1 h2
    · exact (le_antisymm h1 hx.1) ▸ hgL_eq
    · rfl
    · exact (le_antisymm hx.2 (not_lt.mp h2)) ▸ hgR_eq
  have hφ_R : Set.EqOn φ gR (Set.Icc γ₀ s₁) := fun x hx ↦ by
    dsimp [φ]; split_ifs with h1 h2
    · exact absurd (hβγ.trans_le hx.1) (not_lt_of_ge h1)
    · exact absurd hx.1 (not_le_of_gt h2)
    · rfl
  have h_le_gL : ∀ w ≤ β₀, f β₀ + deriv f β₀ * (w - β₀) ≤ gL w := fun w hw ↦ by
    rw [← hgL_eq, ← hgL_deriv]
    rcases eq_or_lt_of_le hw with rfl | hlt
    · simp
    · have hsl := hgL_conv.slope_le_deriv (Set.mem_univ w) (Set.mem_univ β₀) hlt
        (hgL_cd.differentiable (by norm_num) β₀)
      rw [slope_def_field] at hsl
      linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hsl]
  have hsupp1 : ∀ w ∈ Set.Icc s₀ γ₀, φ β₀ + deriv f β₀ * (w - β₀) ≤ φ w := fun w hw ↦ by
    rw [hφ_M ⟨le_rfl, hβγ.le⟩]
    rcases le_or_gt w β₀ with hwβ | hβw
    · rw [hφ_L ⟨hw.1, hwβ⟩]; exact h_le_gL w hwβ
    · rw [hφ_M ⟨hβw.le, hw.2⟩]
      have hsl := hf.deriv_le_slope hβ_U (hsub ⟨hw.1, hw.2.trans hγs1.le⟩) hβw hf_diffL
      rw [slope_def_field] at hsl
      linarith [(le_div_iff₀ (sub_pos.mpr hβw)).mp hsl]
  have hφ_c12 : ConvexOn ℝ (Set.Icc s₀ γ₀) φ :=
    ConvexOn.of_breakpoint hs0β hβγ
      ((hgL_conv.subset (Set.subset_univ _) (convex_Icc s₀ β₀)).congr hφ_L.symm)
      ((hf.subset (fun z (hz : z ∈ Set.Icc β₀ γ₀) ↦
          hsub ⟨hs0β.le.trans hz.1, hz.2.trans hγs1.le⟩) (convex_Icc β₀ γ₀)).congr hφ_M.symm)
      hsupp1
  have hsupp2 : ∀ w ∈ Set.Icc s₀ s₁, φ γ₀ + deriv f γ₀ * (w - γ₀) ≤ φ w := fun w hw ↦ by
    rw [hφ_M ⟨hβγ.le, le_rfl⟩]
    rcases le_or_gt w γ₀ with hwγ | hγw
    · have hle_f : f γ₀ + deriv f γ₀ * (w - γ₀) ≤ f w := by
        rcases eq_or_lt_of_le hwγ with rfl | hlt
        · simp
        · have hsl := hf.slope_le_deriv (hsub hw) hγ_U hlt hf_diffR
          rw [slope_def_field] at hsl
          linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hsl]
      rcases le_or_gt w β₀ with hwβ | hβw
      · have hslope_le : deriv f β₀ ≤ deriv f γ₀ :=
          (hf.deriv_le_slope hβ_U hγ_U hβγ hf_diffL).trans
            (hf.slope_le_deriv hβ_U hγ_U hβγ hf_diffR)
        have hβ_above : f γ₀ + deriv f γ₀ * (β₀ - γ₀) ≤ f β₀ := by
          have hsl := hf.slope_le_deriv hβ_U hγ_U hβγ hf_diffR
          rw [slope_def_field] at hsl
          linarith [(div_le_iff₀ (sub_pos.mpr hβγ)).mp hsl]
        have hmul : deriv f β₀ * (β₀ - w) ≤ deriv f γ₀ * (β₀ - w) :=
          mul_le_mul_of_nonneg_right hslope_le (sub_nonneg.mpr hwβ)
        rw [hφ_L ⟨hw.1, hwβ⟩]; linarith [h_le_gL w hwβ]
      · rw [hφ_M ⟨hβw.le, hwγ⟩]; exact hle_f
    · rw [hφ_R ⟨hγw.le, hw.2⟩, ← hgR_eq, ← hgR_deriv]
      have hsl := hgR_conv.deriv_le_slope (Set.mem_univ γ₀) (Set.mem_univ w) hγw
        (hgR_cd.differentiable (by norm_num) γ₀)
      rw [slope_def_field] at hsl
      linarith [(le_div_iff₀ (sub_pos.mpr hγw)).mp hsl]
  exact ⟨ConvexOn.of_breakpoint (hs0β.trans hβγ) hγs1 hφ_c12
    ((hgR_conv.subset (Set.subset_univ _) (convex_Icc γ₀ s₁)).congr hφ_R.symm) hsupp2,
    hφ_L, hφ_R⟩

private lemma cell_piece_exists {a b : ℝ} (hab : a < b) {U : Set ℝ} (hU_sub : Set.Icc a b ⊆ U)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ U f) {r : ℝ} (hr_pos : 0 < r) (hr_len : r ≤ (b - a) / 4) :
    ∃ (gP : ℝ → ℝ) (a' b' : ℝ),
      ContDiff ℝ 2 gP ∧ ConvexOn ℝ Set.univ gP ∧
      a < a' ∧ a' + r < b' ∧ b' < b ∧ a' - a ≤ 3 * r / 2 ∧ b - b' ≤ 3 * r / 2 ∧
      gP a' = f a' ∧ deriv gP a' = deriv f a' ∧ DifferentiableAt ℝ f a' ∧
      gP b' = f b' ∧ deriv gP b' = deriv f b' ∧ DifferentiableAt ℝ f b' ∧
      MeasureTheory.volume {x ∈ Set.Icc a' b' | f x ≠ gP x} < ENNReal.ofReal (r / 2) := by
  have hf_Ioo : ConvexOn ℝ (Set.Ioo a b) f :=
    hf.subset (fun z hz ↦ hU_sub (Set.Ioo_subset_Icc_self hz)) (convex_Ioo a b)
  obtain ⟨gP, E, hgP_cd, hgP_conv, hE_sub, hE_comp, _, hE_vol, hgP_eq, hgP_deriv⟩ :=
    lemmaT9_perfect hab hf_Ioo (half_pos hr_pos)
  have hE_ne : E.Nonempty := by
    by_contra! hnot
    have h1 : ENNReal.ofReal (b - a) < ENNReal.ofReal (r / 2) := by
      rw [← Real.volume_Ioo, ← Set.sdiff_empty (s := Set.Ioo a b), ← hnot]; exact hE_vol
    linarith [(ENNReal.ofReal_lt_ofReal_iff (half_pos hr_pos)).mp h1]
  set p : ℝ := sInf E
  set q : ℝ := sSup E
  have hpE : p ∈ E := hE_comp.sInf_mem hE_ne
  have hqE : q ∈ E := hE_comp.sSup_mem hE_ne
  have hp_gap : p - a < r / 2 := by
    have hsub : Set.Ioo a p ⊆ Set.Ioo a b \ E := fun z hz ↦
      ⟨⟨hz.1, hz.2.trans (hE_sub hpE).2⟩, fun hzE ↦ hz.2.not_ge (csInf_le hE_comp.bddBelow hzE)⟩
    have hvol : ENNReal.ofReal (p - a) ≤ MeasureTheory.volume (Set.Ioo a b \ E) := by
      rw [← Real.volume_Ioo]; exact MeasureTheory.measure_mono hsub
    rcases le_or_gt (p - a) 0 with hle | hpos
    · linarith
    · exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr_pos)).mp (hvol.trans_lt hE_vol)
  have hq_gap : b - q < r / 2 := by
    have hsub : Set.Ioo q b ⊆ Set.Ioo a b \ E := fun z hz ↦
      ⟨⟨(hE_sub hqE).1.trans hz.1, hz.2⟩, fun hzE ↦ hz.1.not_ge (le_csSup hE_comp.bddAbove hzE)⟩
    have hvol : ENNReal.ofReal (b - q) ≤ MeasureTheory.volume (Set.Ioo a b \ E) := by
      rw [← Real.volume_Ioo]; exact MeasureTheory.measure_mono hsub
    rcases le_or_gt (b - q) 0 with hle | hpos
    · linarith
    · exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr_pos)).mp (hvol.trans_lt hE_vol)
  set G : Set ℝ := E ∩ {x : ℝ | DifferentiableAt ℝ f x}
  have hndiff_null : MeasureTheory.volume {x ∈ U | ¬ DifferentiableAt ℝ f x} = 0 := by
    refine MeasureTheory.measure_mono_null (fun x ⟨hxU, hnd⟩ ↦ ?_)
      (ae_iff.mp (hf.ae_differentiableAt_of_mem (μ := MeasureTheory.volume)))
    exact fun hd ↦ hnd (hd hxU)
  have hG_vol : MeasureTheory.volume (Set.Ioo a b \ G) < ENNReal.ofReal r := by
    have hsub : Set.Ioo a b \ G ⊆ (Set.Ioo a b \ E) ∪ {x ∈ U | ¬ DifferentiableAt ℝ f x} := by
      intro x ⟨hx, hxG⟩
      by_cases hxE : x ∈ E
      · exact Or.inr ⟨hU_sub (Set.Ioo_subset_Icc_self hx), fun hd ↦ hxG ⟨hxE, hd⟩⟩
      · exact Or.inl ⟨hx, hxE⟩
    calc MeasureTheory.volume (Set.Ioo a b \ G)
        ≤ MeasureTheory.volume ((Set.Ioo a b \ E) ∪ {x ∈ U | ¬ DifferentiableAt ℝ f x}) :=
            MeasureTheory.measure_mono hsub
      _ ≤ MeasureTheory.volume (Set.Ioo a b \ E) +
            MeasureTheory.volume {x ∈ U | ¬ DifferentiableAt ℝ f x} :=
          MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume (Set.Ioo a b \ E) := by rw [hndiff_null, add_zero]
      _ < ENNReal.ofReal (r / 2) := hE_vol
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨a', ha'_Icc, ha'_G⟩ : ∃ z ∈ Set.Icc p (p + r), z ∈ G := by
    refine MeasureTheory.exists_mem_of_measure_sdiff_lt G ?_
    have hsub : Set.Icc p (p + r) \ G ⊆ Set.Ioo a b \ G := fun z ⟨hz, hzG⟩ ↦
      ⟨⟨(hE_sub hpE).1.trans_le hz.1, by linarith [hz.2, (hE_sub hqE).2]⟩, hzG⟩
    rw [show p + r - p = r by ring]
    exact (MeasureTheory.measure_mono hsub).trans_lt hG_vol
  obtain ⟨b', hb'_Icc, hb'_G⟩ : ∃ z ∈ Set.Icc (q - r) q, z ∈ G := by
    refine MeasureTheory.exists_mem_of_measure_sdiff_lt G ?_
    have hsub : Set.Icc (q - r) q \ G ⊆ Set.Ioo a b \ G := fun z ⟨hz, hzG⟩ ↦
      ⟨⟨by linarith [hz.1, (hE_sub hpE).1], hz.2.trans_lt (hE_sub hqE).2⟩, hzG⟩
    rw [show q - (q - r) = r by ring]
    exact (MeasureTheory.measure_mono hsub).trans_lt hG_vol
  have hdiff_sub : {x ∈ Set.Icc a' b' | f x ≠ gP x} ⊆ Set.Ioo a b \ E := fun x ⟨hx, hne⟩ ↦
    ⟨⟨(hE_sub hpE).1.trans_le (ha'_Icc.1.trans hx.1),
      (hx.2.trans hb'_Icc.2).trans_lt (hE_sub hqE).2⟩, fun hxE ↦ hne (hgP_eq x hxE).symm⟩
  exact ⟨gP, a', b', hgP_cd, hgP_conv,
    (hE_sub hpE).1.trans_le ha'_Icc.1, by linarith [ha'_Icc.2, hb'_Icc.1],
    hb'_Icc.2.trans_lt (hE_sub hqE).2, by linarith [ha'_Icc.2], by linarith [hb'_Icc.1],
    hgP_eq a' ha'_G.1, hgP_deriv a' ha'_G.1 ha'_G.2, ha'_G.2,
    hgP_eq b' hb'_G.1, hgP_deriv b' hb'_G.1 hb'_G.2, hb'_G.2,
    (MeasureTheory.measure_mono hdiff_sub).trans_lt hE_vol⟩

private lemma bridge_piece_exists {β₀ γ₀ η : ℝ} (hβγ : β₀ < γ₀) (hη_pos : 0 < η)
    {U : Set ℝ} (hsub : Set.Icc (β₀ - 2 * η) (γ₀ + 2 * η) ⊆ U)
    {f gL gR : ℝ → ℝ} (hf : ConvexOn ℝ U f)
    (hgL_cd : ContDiff ℝ 2 gL) (hgL_conv : ConvexOn ℝ Set.univ gL)
    (hgL_eq : gL β₀ = f β₀) (hgL_deriv : deriv gL β₀ = deriv f β₀)
    (hf_diffL : DifferentiableAt ℝ f β₀)
    (hgR_cd : ContDiff ℝ 2 gR) (hgR_conv : ConvexOn ℝ Set.univ gR)
    (hgR_eq : gR γ₀ = f γ₀) (hgR_deriv : deriv gR γ₀ = deriv f γ₀)
    (hf_diffR : DifferentiableAt ℝ f γ₀) :
    ∃ h : ℝ → ℝ, ContDiff ℝ 2 h ∧ ConvexOn ℝ Set.univ h ∧
      (∀ x ∈ Set.Icc (β₀ - 2 * η) (β₀ - η), h x = gL x) ∧
      (∀ x ∈ Set.Icc (γ₀ + η) (γ₀ + 2 * η), h x = gR x) := by
  set s₀ : ℝ := β₀ - 2 * η
  set s₁ : ℝ := γ₀ + 2 * η
  have hs0β : s₀ < β₀ := by dsimp [s₀]; linarith
  have hγs1 : γ₀ < s₁ := by dsimp [s₁]; linarith
  let φ : ℝ → ℝ := fun x ↦ if x ≤ β₀ then gL x else if x < γ₀ then f x else gR x
  obtain ⟨hφ_conv, hφ_L, hφ_R⟩ :=
    piecewise_bridge_convexOn hs0β hβγ hγs1 hsub hf
      hgL_cd hgL_conv hgL_eq hgL_deriv hf_diffL hgR_cd hgR_conv hgR_eq hgR_deriv hf_diffR
  obtain ⟨h₀, hh₀_cd, hh₀_conv, hh₀_eq⟩ := lemmaT11 hs0β hβγ hγs1 hφ_conv
    (hgL_cd.contDiffOn.congr (fun x hx ↦ hφ_L hx))
    (hgR_cd.contDiffOn.congr (fun x hx ↦ hφ_R hx)) hη_pos
  obtain ⟨h, hh_cd, hh_conv, hh_ext⟩ :=
    hh₀_conv.exists_contDiff_two_extend_Icc (hs0β.trans (hβγ.trans hγs1)) hh₀_cd
  refine ⟨h, hh_cd, hh_conv, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_s01 : x ∈ Set.Icc s₀ s₁ := ⟨hx.1, hx.2.trans (by linarith)⟩
    exact (hh_ext hx_s01).trans ((hh₀_eq x (Or.inl ⟨hx.1, hx.2⟩)).symm.trans
      (hφ_L ⟨hx.1, hx.2.trans (by linarith)⟩))
  · have hx_s01 : x ∈ Set.Icc s₀ s₁ := ⟨(hs0β.le.trans hβγ.le).trans (by linarith [hx.1]), hx.2⟩
    exact (hh_ext hx_s01).trans ((hh₀_eq x (Or.inr ⟨hx.1, hx.2⟩)).symm.trans
      (hφ_R ⟨by linarith [hx.1], hx.2⟩))

/-- **General one-dimensional $C^2$-Lusin and weighted-uniform approximation** on any nonempty
open convex subset `U ⊆ ℝ`: for every convex `f : ℝ → ℝ` on `U`, every `ε₀ > 0`, and every
continuous strictly positive gauge `ε : ℝ → ℝ` on `U`, there exists a convex function `g` of class
$C^2$ on `U` agreeing with `f` outside a set of measure `< ENNReal.ofReal ε₀` and satisfying
`|f x - g x| < ε x` for all `x ∈ U`. -/
theorem theoremT3_of_isOpen_convex
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_ne : U.Nonempty)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ U f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {ε : ℝ → ℝ} (hε_cont : ContinuousOn ε U) (hε_pos : ∀ x ∈ U, 0 < ε x) :
    ∃ g : ℝ → ℝ,
      ContDiffOn ℝ 2 g U ∧ ConvexOn ℝ U g ∧
      MeasureTheory.volume {x ∈ U | f x ≠ g x} < ENNReal.ofReal ε₀ ∧
      ∀ x ∈ U, |f x - g x| < ε x := by
  classical
  obtain ⟨α, hα_mono, hα_mem, hα_cover⟩ := Convex.exists_int_exhaustion hU_open hU_conv hU_ne
  have hIcc_U : ∀ i j : ℤ, Set.Icc (α i) (α j) ⊆ U :=
    fun i j z hz ↦ hU_conv.ordConnected.out (hα_mem i) (hα_mem j) hz
  let L : ℤ → ℝ := fun k ↦
    max |(f (α (k - 1)) - f (α (k - 2))) / (α (k - 1) - α (k - 2))|
      |(f (α (k + 3)) - f (α (k + 2))) / (α (k + 3) - α (k + 2))| + 1
  have hL_pos : ∀ k, 0 < L k := fun _ ↦ by positivity
  have hLip : ∀ k : ℤ, ∀ u ∈ Set.Icc (α (k - 1)) (α (k + 2)),
      ∀ v ∈ Set.Icc (α (k - 1)) (α (k + 2)), |f u - f v| ≤ L k * |u - v| := fun k ↦
    hf.lipschitzOn_Icc (hα_mem (k - 2)) (hα_mem (k - 1)) (hα_mem (k + 2)) (hα_mem (k + 3))
      (hα_mono (by omega)) (hα_mono (by omega))
  have hm_ex : ∀ k : ℤ, ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Set.Icc (α k) (α (k + 1)), m ≤ ε x := fun k ↦
    let ⟨xmin, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨α k, left_mem_Icc.mpr (hα_mono (lt_add_one k)).le⟩ (hε_cont.mono (hIcc_U k (k + 1)))
    ⟨ε xmin, hε_pos xmin (hIcc_U k (k + 1) hxm), fun _ hx ↦ hmin hx⟩
  choose m hm_pos hm_le using hm_ex
  let blk : ℤ → ℝ := fun k ↦
    min (m k / (8 * L k)) (min ((α k - α (k - 1)) / 2) ((α (k + 2) - α (k + 1)) / 2))
  have hblk_pos : ∀ k, 0 < blk k := fun k ↦
    lt_min (div_pos (hm_pos k) (mul_pos (by norm_num) (hL_pos k)))
      (lt_min (half_pos (sub_pos.mpr (hα_mono (by omega))))
        (half_pos (sub_pos.mpr (hα_mono (by omega)))))
  let w : ℤ → ℝ := fun j ↦
    min (blk (j - 1)) (min (blk j) (min (blk (j + 1)) (blk (j + 2)))) / 256
  have hw_pos : ∀ j, 0 < w j := fun j ↦
    div_pos (lt_min (hblk_pos _) (lt_min (hblk_pos _) (lt_min (hblk_pos _) (hblk_pos _))))
      (by norm_num)
  let r : ℤ → ℝ := fun j ↦
    min (w j) (min ((α (j + 1) - α j) / 4) ((ε₀ / 32) * (1 / 4 : ℝ) ^ j.natAbs))
  have hr_pos : ∀ j, 0 < r j := fun j ↦
    lt_min (hw_pos j)
      (lt_min (div_pos (sub_pos.mpr (hα_mono (lt_add_one j))) (by norm_num)) (by positivity))
  have hr_len : ∀ j, r j ≤ (α (j + 1) - α j) / 4 := fun _ ↦
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_geom : ∀ j, r j ≤ (ε₀ / 32) * (1 / 4 : ℝ) ^ j.natAbs := fun _ ↦
    (min_le_right _ _).trans (min_le_right _ _)
  have hr_w : ∀ j, r j ≤ w j := fun _ ↦ min_le_left _ _
  have hblk_sub_le : ∀ k : ℤ,
      2 * r (k - 2) + 10 * r (k - 1) + 10 * r k + 8 * r (k + 1) ≤ blk k / 8 := fun k ↦ by
    have h0 : r (k - 2) ≤ blk k / 256 := (hr_w (k - 2)).trans (div_le_div_of_nonneg_right
      (by convert (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)) using 2
          ring) (by norm_num))
    have h1 : r (k - 1) ≤ blk k / 256 := (hr_w (k - 1)).trans (div_le_div_of_nonneg_right
      (by convert (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) using 2
          ring) (by norm_num))
    have h2 : r k ≤ blk k / 256 := (hr_w k).trans (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num))
    have h3 : r (k + 1) ≤ blk k / 256 := (hr_w (k + 1)).trans (div_le_div_of_nonneg_right
      (by convert min_le_left (blk ((k + 1) - 1)) _ using 2; ring) (by norm_num))
    linarith [hblk_pos k]
  choose gP a' b' hsp using fun j ↦
    cell_piece_exists (hα_mono (lt_add_one j)) (hIcc_U j (j + 1)) hf (hr_pos j) (hr_len j)
  let η : ℤ → ℝ := fun m ↦
    min ((b' m - a' m) / 5) (min ((b' (m + 1) - a' (m + 1)) / 5) (r m))
  have hη_pos : ∀ m, 0 < η m := fun m ↦
    lt_min (div_pos (by linarith [(hsp m).2.2.2.1, hr_pos m]) (by norm_num))
      (lt_min (div_pos (by linarith [(hsp (m + 1)).2.2.2.1, hr_pos (m + 1)]) (by norm_num))
        (hr_pos m))
  have hη_le_left : ∀ m, η m ≤ (b' m - a' m) / 5 := fun _ ↦ min_le_left _ _
  have hη_le_right : ∀ m, η m ≤ (b' (m + 1) - a' (m + 1)) / 5 := fun _ ↦
    (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_r : ∀ m, η m ≤ r m := fun _ ↦ (min_le_right _ _).trans (min_le_right _ _)
  have hb_lt_a : ∀ m : ℤ, b' m < a' (m + 1) := fun m ↦
    (hsp m).2.2.2.2.1.trans (hsp (m + 1)).2.2.1
  have hbridge_ex : ∀ m : ℤ, ∃ h : ℝ → ℝ,
      ContDiff ℝ 2 h ∧ ConvexOn ℝ Set.univ h ∧
      (∀ x ∈ Set.Icc (b' m - 2 * η m) (b' m - η m), h x = gP m x) ∧
      (∀ x ∈ Set.Icc (a' (m + 1) + η m) (a' (m + 1) + 2 * η m), h x = gP (m + 1) x) := fun m ↦ by
    have hb1_lt_α2 : b' (m + 1) < α (m + 2) := by simpa [add_assoc] using (hsp (m + 1)).2.2.2.2.1
    have hs0_U : b' m - 2 * η m ∈ U := hIcc_U m (m + 1)
      ⟨(hsp m).2.2.1.le.trans (by linarith [hη_le_left m, hη_pos m]),
        (by linarith [hη_pos m] : b' m - 2 * η m ≤ b' m).trans (hsp m).2.2.2.2.1.le⟩
    have hs1_U : a' (m + 1) + 2 * η m ∈ U := hIcc_U (m + 1) (m + 2)
      ⟨(hsp (m + 1)).2.2.1.le.trans (by linarith [hη_pos m]),
        (by linarith [hη_le_right m, hη_pos m] : a' (m + 1) + 2 * η m ≤ b' (m + 1)).trans
          hb1_lt_α2.le⟩
    exact bridge_piece_exists (hb_lt_a m) (hη_pos m)
      (fun z hz ↦ hU_conv.ordConnected.out hs0_U hs1_U hz) hf
      (hsp m).1 (hsp m).2.1 (hsp m).2.2.2.2.2.2.2.2.2.2.1
      (hsp m).2.2.2.2.2.2.2.2.2.2.2.1 (hsp m).2.2.2.2.2.2.2.2.2.2.2.2.1
      (hsp (m + 1)).1 (hsp (m + 1)).2.1 (hsp (m + 1)).2.2.2.2.2.2.2.1
      (hsp (m + 1)).2.2.2.2.2.2.2.2.1 (hsp (m + 1)).2.2.2.2.2.2.2.2.2.1
  choose h hh_spec using hbridge_ex
  let idx : ℝ → ℤ := fun x ↦ if hx : x ∈ U then (hα_cover x hx).choose else 0
  have hidx_eq : ∀ (m : ℤ) {x : ℝ}, α m ≤ x → x < α (m + 1) → idx x = m := fun m {x} h1 h2 ↦ by
    have hxU : x ∈ U := hIcc_U m (m + 1) ⟨h1, h2.le⟩
    have hs : α (idx x) ≤ x ∧ x < α (idx x + 1) := by
      dsimp [idx]; split_ifs; exact (hα_cover x hxU).choose_spec
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hα_mono.monotone (Int.add_one_le_iff.mpr hlt)]
    · linarith [hα_mono.monotone (Int.add_one_le_iff.mpr hgt)]
  let g : ℝ → ℝ := fun x ↦
    let m := idx x
    if x ≤ a' m + 3 * η (m - 1) / 2 then h (m - 1) x
    else if b' m - 3 * η m / 2 ≤ x then h m x else gP m x
  have ha_add_lt_b_sub : ∀ m : ℤ, a' m + 2 * η (m - 1) < b' m - 2 * η m := fun m ↦ by
    have h1 := hη_le_right (m - 1); rw [show (m - 1 : ℤ) + 1 = m by ring] at h1
    linarith [hη_le_left m, (hsp m).2.2.2.1, hr_pos m]
  have hg_piece : ∀ (m : ℤ) (x : ℝ), x ∈ Set.Ioo (a' m + η (m - 1)) (b' m - η m) →
      g x = gP m x := fun m x hx ↦ by
    have hidx : idx x = m := hidx_eq m
      ((hsp m).2.2.1.le.trans (by linarith [hx.1, hη_pos (m - 1)]))
      ((by linarith [hx.2, hη_pos m] : x < b' m).trans (hsp m).2.2.2.2.1)
    dsimp [g]; rw [hidx]; split_ifs with hL_le hR_le
    · have heq := (hh_spec (m - 1)).2.2.2 x (by
        rw [show (m - 1 : ℤ) + 1 = m by ring]; exact ⟨hx.1.le, by linarith [hη_pos (m - 1)]⟩)
      rwa [show (m - 1 : ℤ) + 1 = m by ring] at heq
    · exact (hh_spec m).2.2.1 x ⟨by linarith [hη_pos m], hx.2.le⟩
    · rfl
  have hg_bridge : ∀ (m : ℤ) (x : ℝ),
      x ∈ Set.Ioo (b' m - 3 * η m / 2) (a' (m + 1) + 3 * η m / 2) → g x = h m x := fun m x hx ↦ by
    rcases le_or_gt x (α (m + 1)) with hx_le | hx_gt
    · rcases eq_or_lt_of_le hx_le with rfl | hx_lt
      · have hidx : idx (α (m + 1)) = m + 1 :=
          hidx_eq (m + 1) le_rfl (by convert hα_mono (lt_add_one (m + 1)) using 2)
        have hring : (m + 1 : ℤ) - 1 = m := by ring
        have hle : α (m + 1) ≤ a' (m + 1) + 3 * η ((m + 1) - 1) / 2 := by
          rw [hring]; linarith [(hsp (m + 1)).2.2.1, hη_pos m]
        dsimp [g]; rw [hidx]; split_ifs; rw [hring]
      · have hidx : idx x = m := hidx_eq m ((hsp m).2.2.1.le.trans (by
          linarith [ha_add_lt_b_sub m, hx.1, hη_pos (m - 1), hη_pos m])) hx_lt
        have hnotL : ¬ x ≤ a' m + 3 * η (m - 1) / 2 := by
          linarith [ha_add_lt_b_sub m, hx.1, hη_pos (m - 1), hη_pos m]
        have hR : b' m - 3 * η m / 2 ≤ x := hx.1.le
        dsimp [g]; rw [hidx]; split_ifs; rfl
    · have hring1 : (m + 1 : ℤ) - 1 = m := by ring
      have h1 := ha_add_lt_b_sub (m + 1); rw [hring1] at h1
      have h2 := (hsp (m + 1)).2.2.2.2.1
      have hring2 : (m + 1 : ℤ) + 1 = m + 2 := by ring
      rw [hring2] at h2
      have hidx : idx x = m + 1 := hidx_eq (m + 1) hx_gt.le (by
        rw [hring2]; linarith [hx.2, hη_pos m, hη_pos (m + 1)])
      have hle : x ≤ a' (m + 1) + 3 * η ((m + 1) - 1) / 2 := by rw [hring1]; exact hx.2.le
      dsimp [g]; rw [hidx]; split_ifs; rw [hring1]
  have hlocal_c2 : ∀ x ∈ U, ∃ (F : ℝ → ℝ) (p q : ℝ),
      ContDiff ℝ 2 F ∧ ConvexOn ℝ Set.univ F ∧ x ∈ Set.Ioo p q ∧ Set.EqOn g F (Set.Ioo p q) := by
    intro x hxU
    obtain ⟨m, hm1, hm2⟩ := hα_cover x hxU
    have hring_m1 : (m - 1 : ℤ) + 1 = m := by ring
    by_cases hL : x ≤ a' m + 5 * η (m - 1) / 4
    · refine ⟨h (m - 1), b' (m - 1) - 3 * η (m - 1) / 2, a' m + 3 * η (m - 1) / 2,
        (hh_spec (m - 1)).1, (hh_spec (m - 1)).2.1, ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
      · have hb0 := (hsp (m - 1)).2.2.2.2.1; rw [hring_m1] at hb0; linarith [hη_pos (m - 1)]
      · linarith [hη_pos (m - 1)]
      · exact hg_bridge (m - 1) z (by rw [hring_m1]; exact hz)
    · push Not at hL
      by_cases hR : b' m - 5 * η m / 4 ≤ x
      · exact ⟨h m, b' m - 3 * η m / 2, a' (m + 1) + 3 * η m / 2,
          (hh_spec m).1, (hh_spec m).2.1,
          ⟨by linarith [hη_pos m], by linarith [(hsp (m + 1)).2.2.1, hη_pos m]⟩,
          fun z hz ↦ hg_bridge m z hz⟩
      · push Not at hR
        exact ⟨gP m, a' m + η (m - 1), b' m - η m, (hsp m).1, (hsp m).2.1,
          ⟨by linarith [hη_pos (m - 1)], by linarith [hη_pos m]⟩, fun z hz ↦ hg_piece m z hz⟩
  have hg_cd : ContDiffOn ℝ 2 g U := fun x hxU ↦ by
    obtain ⟨F, p, q, hF_cd, _, hx_Ioo, hEq⟩ := hlocal_c2 x hxU
    exact ((hF_cd.contDiffAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx_Ioo) hEq)).contDiffWithinAt
  have hg_conv : ConvexOn ℝ U g := by
    refine convexOn_of_deriv2_nonneg' hU_conv (hg_cd.differentiableOn (by norm_num))
      (fun x hxU ↦ ?_) (fun x hxU ↦ ?_)
    · obtain ⟨F, p, q, hF_cd, _, hx_Ioo, hEq⟩ := hlocal_c2 x hxU
      have hF2_diff : Differentiable ℝ (deriv F) :=
        ((contDiff_succ_iff_deriv.mp
          (show ContDiff ℝ ((1 : ℕ∞ω) + 1) F from hF_cd)).2.2).differentiable (by simp)
      exact deriv_differentiableWithinAt_of_eventuallyEq (hF2_diff x)
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx_Ioo) hEq)
    · obtain ⟨F, p, q, hF_cd, hF_conv, hx_Ioo, hEq⟩ := hlocal_c2 x hxU
      exact deriv2_nonneg_of_eventuallyEq (Set.mem_univ x) isOpen_univ
        (fun z _ ↦ hF_cd.differentiable (by norm_num) z) hF_conv
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx_Ioo) hEq)
  have hcell_vol : ∀ j : ℤ,
      MeasureTheory.volume {x ∈ Set.Icc (α j) (α (j + 1)) | f x ≠ g x} <
        ENNReal.ofReal (8 * r j + 2 * r (j - 1)) := by
    intro j
    set D₁ : Set ℝ := {x ∈ Set.Icc (a' j) (b' j) | f x ≠ gP j x}
    set D₂ : Set ℝ := Set.Icc (α j) (a' j + η (j - 1))
    set D₃ : Set ℝ := Set.Icc (b' j - η j) (α (j + 1))
    have hsub : {x ∈ Set.Icc (α j) (α (j + 1)) | f x ≠ g x} ⊆ D₁ ∪ (D₂ ∪ D₃) := by
      intro x ⟨hx, hne⟩
      rcases le_or_gt x (a' j + η (j - 1)) with hL | hL
      · exact Or.inr (Or.inl ⟨hx.1, hL⟩)
      · rcases lt_or_ge x (b' j - η j) with hR | hR
        · have hxIoo : x ∈ Set.Ioo (a' j + η (j - 1)) (b' j - η j) := ⟨hL, hR⟩
          have hgx : g x = gP j x := hg_piece j x hxIoo
          refine Or.inl ⟨⟨by linarith [hxIoo.1, hη_pos (j - 1)],
            by linarith [hxIoo.2, hη_pos j]⟩, fun heq ↦ hne (heq.trans hgx.symm)⟩
        · exact Or.inr (Or.inr ⟨hR, hx.2⟩)
    have hD₂ : MeasureTheory.volume D₂ ≤ ENNReal.ofReal (2 * r j + 2 * r (j - 1)) := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal
        (by linarith [(hsp j).2.2.2.2.2.1, hη_le_r (j - 1), hr_pos j, hr_pos (j - 1)])
    have hD₃ : MeasureTheory.volume D₃ ≤ ENNReal.ofReal (3 * r j) := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hsp j).2.2.2.2.2.2.1, hη_le_r j, hr_pos j])
    have ha : 0 ≤ r j / 2 := div_nonneg (hr_pos _).le (by norm_num)
    have hb : 0 ≤ 2 * r j + 2 * r (j - 1) :=
      add_nonneg (mul_nonneg (by norm_num) (hr_pos _).le) (mul_nonneg (by norm_num) (hr_pos _).le)
    have hc : 0 ≤ 3 * r j := mul_nonneg (by norm_num) (hr_pos _).le
    have hlt1 : MeasureTheory.volume D₁ + MeasureTheory.volume D₂ <
        ENNReal.ofReal (r j / 2 + (2 * r j + 2 * r (j - 1))) := by
      rw [ENNReal.ofReal_add ha hb]
      exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD₂)
        (hsp j).2.2.2.2.2.2.2.2.2.2.2.2.2 hD₂
    calc MeasureTheory.volume {x ∈ Set.Icc (α j) (α (j + 1)) | f x ≠ g x}
        ≤ MeasureTheory.volume (D₁ ∪ (D₂ ∪ D₃)) := MeasureTheory.measure_mono hsub
      _ ≤ (MeasureTheory.volume D₁ + MeasureTheory.volume D₂) + MeasureTheory.volume D₃ := by
          rw [add_assoc]
          exact (MeasureTheory.measure_union_le _ _).trans
            (add_le_add_right (MeasureTheory.measure_union_le _ _) _)
      _ < ENNReal.ofReal (r j / 2 + (2 * r j + 2 * r (j - 1))) + ENNReal.ofReal (3 * r j) :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD₃) hlt1 hD₃
      _ = ENNReal.ofReal ((r j / 2 + (2 * r j + 2 * r (j - 1))) + 3 * r j) :=
          (ENNReal.ofReal_add (add_nonneg ha hb) hc).symm
      _ ≤ ENNReal.ofReal (8 * r j + 2 * r (j - 1)) :=
          ENNReal.ofReal_le_ofReal (by linarith [hr_pos j])
  have hglobal_vol : MeasureTheory.volume {x ∈ U | f x ≠ g x} < ENNReal.ofReal ε₀ := by
    have hcov : {x ∈ U | f x ≠ g x} ⊆ ⋃ j : ℤ, {x ∈ Set.Icc (α j) (α (j + 1)) | f x ≠ g x} :=
      fun x ⟨hxU, hne⟩ ↦
        let ⟨j, hj1, hj2⟩ := hα_cover x hxU; Set.mem_iUnion.mpr ⟨j, ⟨hj1, hj2.le⟩, hne⟩
    have hterm_le : ∀ j : ℤ, ENNReal.ofReal (8 * r j + 2 * r (j - 1)) ≤
        8 * ENNReal.ofReal (r j) + 2 * ENNReal.ofReal (r (j - 1)) := fun j ↦ by
      rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (hr_pos _).le)
          (mul_nonneg (by norm_num) (hr_pos _).le),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hshift : (∑' j : ℤ, ENNReal.ofReal (r (j - 1))) = ∑' j : ℤ, ENNReal.ofReal (r j) :=
      (Equiv.subRight (1 : ℤ)).tsum_eq (fun j ↦ ENNReal.ofReal (r j))
    have hr_sum_le : (∑' j : ℤ, ENNReal.ofReal (r j)) ≤ ENNReal.ofReal (3 * ε₀ / 32) := by
      calc (∑' j : ℤ, ENNReal.ofReal (r j))
          ≤ ∑' j : ℤ, ENNReal.ofReal (ε₀ / 32) * ENNReal.ofReal ((1 / 4 : ℝ) ^ j.natAbs) :=
              tsum_le_tsum fun j ↦ by
                rw [← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_le_ofReal (hr_geom j)
        _ = ENNReal.ofReal (ε₀ / 32) * ∑' j : ℤ, ENNReal.ofReal ((1 / 4 : ℝ) ^ j.natAbs) :=
              ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (ε₀ / 32) * ENNReal.ofReal 3 := by
              rw [show ENNReal.ofReal 3 = (3 : ℝ≥0∞) by norm_num]
              gcongr; exact tsum_int_ofReal_one_div_four
        _ = ENNReal.ofReal (3 * ε₀ / 32) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have h_union_le : MeasureTheory.volume {x ∈ U | f x ≠ g x} ≤
        ENNReal.ofReal (30 * ε₀ / 32) := by
      calc MeasureTheory.volume {x ∈ U | f x ≠ g x}
          ≤ ∑' j : ℤ, MeasureTheory.volume {x ∈ Set.Icc (α j) (α (j + 1)) | f x ≠ g x} :=
              (MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_iUnion_le _)
        _ ≤ ∑' j : ℤ, (8 * ENNReal.ofReal (r j) + 2 * ENNReal.ofReal (r (j - 1))) :=
              tsum_le_tsum fun j ↦ (hcell_vol j).le.trans (hterm_le j)
        _ = 10 * (∑' j : ℤ, ENNReal.ofReal (r j)) := by
              rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hshift, ← add_mul]
              norm_num
        _ ≤ ENNReal.ofReal 10 * ENNReal.ofReal (3 * ε₀ / 32) := by
              rw [show ENNReal.ofReal 10 = (10 : ℝ≥0∞) by norm_num]; gcongr
        _ = ENNReal.ofReal (30 * ε₀ / 32) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    exact h_union_le.trans_lt (ENNReal.ofReal_lt_ofReal_iff hε₀ |>.mpr (by linarith))
  refine ⟨g, hg_cd, hg_conv, hglobal_vol, fun x hxU ↦ ?_⟩
  obtain ⟨k, hk1, hk2⟩ := hα_cover x hxU
  have hk_Icc : x ∈ Set.Icc (α k) (α (k + 1)) := ⟨hk1, hk2.le⟩
  set ξ : ℝ := blk k / 2
  have hx_sub : Set.Icc (x - ξ) (x + ξ) ⊆ Set.Icc (α (k - 1)) (α (k + 2)) := by
    have h1 : blk k ≤ (α k - α (k - 1)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : blk k ≤ (α (k + 2) - α (k + 1)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hα_prev : α (k - 1) < α k := hα_mono (sub_one_lt k)
    have hα_next : α (k + 1) < α (k + 2) := hα_mono (by omega)
    exact fun z hz ↦ ⟨by dsimp [ξ] at hz; linarith [hz.1], by dsimp [ξ] at hz; linarith [hz.2]⟩
  have hblock_vol : MeasureTheory.volume
      {y ∈ Set.Icc (α (k - 1)) (α (k + 2)) | f y ≠ g y} < ENNReal.ofReal (ξ / 4) := by
    set S₁ := {y ∈ Set.Icc (α (k - 1)) (α k) | f y ≠ g y}
    set S₂ := {y ∈ Set.Icc (α k) (α (k + 1)) | f y ≠ g y}
    set S₃ := {y ∈ Set.Icc (α (k + 1)) (α (k + 2)) | f y ≠ g y}
    have hcov3 : {y ∈ Set.Icc (α (k - 1)) (α (k + 2)) | f y ≠ g y} ⊆ S₁ ∪ (S₂ ∪ S₃) := by
      intro y ⟨hy, hne⟩
      rcases le_total y (α k) with hyk | hky
      · exact Or.inl ⟨⟨hy.1, hyk⟩, hne⟩
      · rcases le_total y (α (k + 1)) with hyk1 | hk1y
        · exact Or.inr (Or.inl ⟨⟨hky, hyk1⟩, hne⟩)
        · exact Or.inr (Or.inr ⟨⟨hk1y, hy.2⟩, hne⟩)
    have hlt1 := hcell_vol (k - 1)
    rw [show (k - 1 : ℤ) + 1 = k by ring, show (k - 1 : ℤ) - 1 = k - 2 by ring] at hlt1
    have hlt3 := hcell_vol (k + 1)
    rw [show (k + 1 : ℤ) - 1 = k by ring, show (k + 1 : ℤ) + 1 = k + 2 by ring] at hlt3
    have ha : 0 ≤ 8 * r (k - 1) + 2 * r (k - 2) :=
      add_nonneg (mul_nonneg (by norm_num) (hr_pos _).le) (mul_nonneg (by norm_num) (hr_pos _).le)
    have hb : 0 ≤ 8 * r k + 2 * r (k - 1) :=
      add_nonneg (mul_nonneg (by norm_num) (hr_pos _).le) (mul_nonneg (by norm_num) (hr_pos _).le)
    have hc : 0 ≤ 8 * r (k + 1) + 2 * r k :=
      add_nonneg (mul_nonneg (by norm_num) (hr_pos _).le) (mul_nonneg (by norm_num) (hr_pos _).le)
    calc MeasureTheory.volume {y ∈ Set.Icc (α (k - 1)) (α (k + 2)) | f y ≠ g y}
        ≤ (MeasureTheory.volume S₁ + MeasureTheory.volume S₂) + MeasureTheory.volume S₃ := by
          rw [add_assoc]
          exact (MeasureTheory.measure_mono hcov3).trans ((MeasureTheory.measure_union_le _ _).trans
            (add_le_add_right (MeasureTheory.measure_union_le _ _) _))
      _ < (ENNReal.ofReal (8 * r (k - 1) + 2 * r (k - 2)) +
            ENNReal.ofReal (8 * r k + 2 * r (k - 1))) +
            ENNReal.ofReal (8 * r (k + 1) + 2 * r k) :=
          ENNReal.add_lt_add (ENNReal.add_lt_add hlt1 (hcell_vol k)) hlt3
      _ = ENNReal.ofReal (((8 * r (k - 1) + 2 * r (k - 2)) + (8 * r k + 2 * r (k - 1))) +
            (8 * r (k + 1) + 2 * r k)) := by
          rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc]
      _ ≤ ENNReal.ofReal (ξ / 4) := ENNReal.ofReal_le_ofReal (by
          change _ ≤ blk k / 2 / 4; linarith [hblk_sub_le k])
  have hex_eq : ∀ {p q : ℝ}, ξ / 4 ≤ q - p → Set.Icc p q ⊆ Set.Icc (α (k - 1)) (α (k + 2)) →
      ∃ z ∈ Set.Icc p q, f z = g z := by
    intro p q hlen hsub
    refine MeasureTheory.exists_mem_of_measure_sdiff_lt {y : ℝ | f y = g y} ?_
    have hsdiff : Set.Icc p q \ {y : ℝ | f y = g y} ⊆
        {y ∈ Set.Icc (α (k - 1)) (α (k + 2)) | f y ≠ g y} := fun y ⟨hy, hne⟩ ↦ ⟨hsub hy, hne⟩
    exact (MeasureTheory.measure_mono hsdiff).trans_lt
      (hblock_vol.trans_le (ENNReal.ofReal_le_ofReal hlen))
  have hξ_pos : 0 < ξ := half_pos (hblk_pos k)
  obtain ⟨z₁, hz₁_Icc, hz₁_eq⟩ := hex_eq (p := x - ξ) (q := x - ξ / 2) (by linarith)
    (fun z hz ↦ hx_sub ⟨hz.1, by linarith [hz.2]⟩)
  obtain ⟨z₂, hz₂_Icc, hz₂_eq⟩ := hex_eq (p := x) (q := x + ξ / 3) (by linarith)
    (fun z hz ↦ hx_sub ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  obtain ⟨z₃, hz₃_Icc, hz₃_eq⟩ := hex_eq (p := x + 2 * ξ / 3) (q := x + ξ) (by linarith)
    (fun z hz ↦ hx_sub ⟨by linarith [hz.1], hz.2⟩)
  have hz₁₂ : z₁ < z₂ := by linarith [hz₁_Icc.2, hz₂_Icc.1]
  have hz₂₃ : z₂ < z₃ := by linarith [hz₂_Icc.2, hz₃_Icc.1]
  have hz₁₃_sub : Set.Icc z₁ z₃ ⊆ Set.Icc (α (k - 1)) (α (k + 2)) := fun z hz ↦
    hx_sub ⟨hz₁_Icc.1.trans hz.1, hz.2.trans hz₃_Icc.2⟩
  have hT10 := lemmaT10_pointwise hz₁₂ hz₂₃
    (hf.subset (hz₁₃_sub.trans (hIcc_U (k - 1) (k + 2))) (convex_Icc z₁ z₃))
    (fun u hu v hv ↦ hLip k u (hz₁₃_sub hu) v (hz₁₃_sub hv))
    (hg_conv.subset (hz₁₃_sub.trans (hIcc_U (k - 1) (k + 2))) (convex_Icc z₁ z₃))
    hz₁_eq hz₂_eq hz₃_eq x ⟨by linarith [hz₁_Icc.2], by linarith [hz₃_Icc.1]⟩
  have hlen_le : |z₃ - z₁| ≤ 2 * ξ := by
    rw [abs_of_pos (sub_pos.mpr (hz₁₂.trans hz₂₃))]; linarith [hz₁_Icc.1, hz₃_Icc.2]
  have hξ_le_mk : ξ ≤ m k / (16 * L k) := by
    have h1 : blk k ≤ m k / (8 * L k) := min_le_left _ _
    dsimp [ξ]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact (min_le_left _ _).trans_eq (by field_simp; ring)
  have h4Lξ_lt : 4 * L k * ξ < m k := by
    have hL_ne : L k ≠ 0 := (hL_pos k).ne'
    have h1 := mul_le_mul_of_nonneg_left hξ_le_mk (show 0 ≤ 4 * L k by positivity)
    have h2 : 4 * L k * (m k / (16 * L k)) = m k / 4 := by field_simp; ring
    linarith [hm_pos k]
  calc |f x - g x| ≤ 2 * L k * |z₃ - z₁| := hT10
    _ ≤ 2 * L k * (2 * ξ) := mul_le_mul_of_nonneg_left hlen_le (by positivity)
    _ = 4 * L k * ξ := by ring
    _ < m k := h4Lξ_lt
    _ ≤ ε x := hm_le k x hk_Icc

/-- **One-dimensional $C^2$-Lusin and weighted-uniform approximation** on arbitrary extended-real
open intervals `Real.eIoo a b ⊆ ℝ` (`-∞ ≤ a < b ≤ ∞`): for every convex function `f : ℝ → ℝ` on
`Real.eIoo a b`, every `ε₀ > 0`, and every continuous strictly positive gauge `ε` on
`Real.eIoo a b`, there exists `g : ℝ → ℝ` that is $C^2$ and convex on `Real.eIoo a b`, satisfies
`MeasureTheory.volume {x ∈ Real.eIoo a b | f x ≠ g x} < ENNReal.ofReal ε₀`, and satisfies
`|f x - g x| < ε x` for every `x ∈ Real.eIoo a b`. -/
theorem theoremT3
    {a b : EReal} (hab : a < b) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Real.eIoo a b) f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {ε : ℝ → ℝ} (hε_cont : ContinuousOn ε (Real.eIoo a b))
    (hε_pos : ∀ x ∈ Real.eIoo a b, 0 < ε x) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Real.eIoo a b) ∧ ConvexOn ℝ (Real.eIoo a b) g ∧
      MeasureTheory.volume {x ∈ Real.eIoo a b | f x ≠ g x} < ENNReal.ofReal ε₀ ∧
      ∀ x ∈ Real.eIoo a b, |f x - g x| < ε x :=
  theoremT3_of_isOpen_convex (Real.isOpen_eIoo a b) (Real.ordConnected_eIoo a b).convex
    (Real.eIoo_nonempty_iff.mpr hab) hf hε₀ hε_cont hε_pos

/-- **Literal subtype-domain $C^2$-Lusin and weighted-uniform approximation** on
`{x : ℝ // x ∈ Real.eIoo a b}`: for every convex function `f` and continuous strictly positive gauge
`ε` defined on `{x : ℝ // x ∈ Real.eIoo a b}` and every `ε₀ > 0`, there exists a convex function
`g` on `{x : ℝ // x ∈ Real.eIoo a b}` whose zero-extension to `ℝ` is $C^2$ on `Real.eIoo a b`,
which agrees with `f` outside a set of Lebesgue measure `< ENNReal.ofReal ε₀`, and which satisfies
`|f x - g x| < ε x` for all `x`. -/
theorem theoremT3_subtype
    {a b : EReal} (hab : a < b) {f : {x : ℝ // x ∈ Real.eIoo a b} → ℝ}
    (hf : ∀ (x y : {x : ℝ // x ∈ Real.eIoo a b}) {u v : ℝ}
      (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1),
      f ⟨u * x.1 + v * y.1, (Real.ordConnected_eIoo a b).convex x.2 y.2 hu hv huv⟩ ≤
        u * f x + v * f y)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {ε : {x : ℝ // x ∈ Real.eIoo a b} → ℝ}
    (hε_cont : Continuous ε) (hε_pos : ∀ x, 0 < ε x) :
    ∃ g : {x : ℝ // x ∈ Real.eIoo a b} → ℝ,
      ContDiffOn ℝ 2 (Function.extend Subtype.val g 0) (Real.eIoo a b) ∧
      (∀ (x y : {x : ℝ // x ∈ Real.eIoo a b}) {u v : ℝ}
        (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1),
        g ⟨u * x.1 + v * y.1, (Real.ordConnected_eIoo a b).convex x.2 y.2 hu hv huv⟩ ≤
          u * g x + v * g y) ∧
      MeasureTheory.volume
        (Subtype.val '' {x : {x : ℝ // x ∈ Real.eIoo a b} | f x ≠ g x}) <
        ENNReal.ofReal ε₀ ∧
      ∀ x, |f x - g x| < ε x := by
  let F : ℝ → ℝ := Function.extend Subtype.val f 0
  let E : ℝ → ℝ := Function.extend Subtype.val ε 0
  have hF_eq : ∀ (x : ℝ) (hx : x ∈ Real.eIoo a b), F x = f ⟨x, hx⟩ :=
    fun x hx ↦ Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩
  have hE_eq : ∀ (x : ℝ) (hx : x ∈ Real.eIoo a b), E x = ε ⟨x, hx⟩ :=
    fun x hx ↦ Subtype.val_injective.extend_apply ε 0 ⟨x, hx⟩
  have hF_conv : ConvexOn ℝ (Real.eIoo a b) F :=
    ⟨(Real.ordConnected_eIoo a b).convex, fun x hx y hy u v hu hv huv ↦ by
      rw [hF_eq _ ((Real.ordConnected_eIoo a b).convex hx hy hu hv huv), hF_eq x hx, hF_eq y hy]
      exact hf ⟨x, hx⟩ ⟨y, hy⟩ hu hv huv⟩
  have hE_cont : ContinuousOn E (Real.eIoo a b) := by
    rwa [continuousOn_iff_continuous_domRestrict,
      show (Real.eIoo a b).domRestrict E = ε from funext fun x ↦ hE_eq x.1 x.2]
  obtain ⟨g₀, hg₀_cd, hg₀_conv, hg₀_vol, hg₀_est⟩ :=
    theoremT3 hab hF_conv hε₀ hE_cont fun x hx ↦ hE_eq x hx ▸ hε_pos ⟨x, hx⟩
  let g : {x : ℝ // x ∈ Real.eIoo a b} → ℝ := fun x ↦ g₀ x.1
  have hG_eq : ∀ x ∈ Real.eIoo a b, Function.extend Subtype.val g 0 x = g₀ x :=
    fun x hx ↦ Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩
  have himg : Subtype.val '' {x : {x : ℝ // x ∈ Real.eIoo a b} | f x ≠ g x} =
      {x ∈ Real.eIoo a b | F x ≠ g₀ x} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hx, hne⟩ ↦ ⟨hx, hF_eq x hx ▸ hne⟩, fun ⟨hx, hne⟩ ↦ ⟨hx, hF_eq x hx ▸ hne⟩⟩
  exact ⟨g, hg₀_cd.congr hG_eq, fun x y _ _ hu hv huv ↦ hg₀_conv.2 x.2 y.2 hu hv huv,
    himg ▸ hg₀_vol, fun x ↦ by simpa only [hF_eq x.1 x.2, hE_eq x.1 x.2] using hg₀_est x.1 x.2⟩

/-! ### 2. Boundary Continuity Remark on Compact Intervals -/

/-- **Boundary continuity and endpoint preservation on compact intervals** (arbitrary continuous
positive gauge): if `a < b`, `f : ℝ → ℝ` is convex on `Set.Ioo a b` and continuous on `Set.Icc a b`,
`ε₀ > 0`, and `ε : ℝ → ℝ` is continuous and strictly positive on `Set.Ioo a b`, then there exists
`g : ℝ → ℝ` continuous on `Set.Icc a b`, $C^2$ on `Set.Ioo a b`, and convex on `Set.Icc a b` such
that `g a = f a`, `g b = f b`,
`MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ g x} < ENNReal.ofReal ε₀`, and `|f x - g x| < ε x`
for all `x ∈ Set.Ioo a b`. -/
theorem theoremT3_continuousOn_Icc
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ioo a b) f) (hf_cont : ContinuousOn f (Set.Icc a b))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {ε : ℝ → ℝ} (hε_cont : ContinuousOn ε (Set.Ioo a b))
    (hε_pos : ∀ x ∈ Set.Ioo a b, 0 < ε x) :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Icc a b) ∧ ContDiffOn ℝ 2 g (Set.Ioo a b) ∧
      ConvexOn ℝ (Set.Icc a b) g ∧ g a = f a ∧ g b = f b ∧
      MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ g x} < ENNReal.ofReal ε₀ ∧
      ∀ x ∈ Set.Ioo a b, |f x - g x| < ε x := by
  classical
  let ε' : ℝ → ℝ := fun x ↦ min (ε x) (min (x - a) (b - x))
  have hε'_cont : ContinuousOn ε' (Set.Ioo a b) :=
    hε_cont.inf ((continuousOn_id.sub continuousOn_const).inf
      (continuousOn_const.sub continuousOn_id))
  have hε'_pos : ∀ x ∈ Set.Ioo a b, 0 < ε' x := fun x hx ↦
    lt_min (hε_pos x hx) (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  obtain ⟨g₀, hg₀_cd, hg₀_conv, hg₀_vol, hg₀_est⟩ :=
    theoremT3_of_isOpen_convex isOpen_Ioo (convex_Ioo a b)
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩ hf_conv hε₀ hε'_cont hε'_pos
  let g : ℝ → ℝ := fun x ↦ if x = a then f a else if x = b then f b else g₀ x
  have hga : g a = f a := by simp [g]
  have hgb : g b = f b := by simp [g, hab.ne']
  have hg_Ioo : Set.EqOn g g₀ (Set.Ioo a b) := fun x hx ↦ by simp [g, hx.1.ne', hx.2.ne]
  have hg_cd : ContDiffOn ℝ 2 g (Set.Ioo a b) := hg₀_cd.congr hg_Ioo
  have hg_est : ∀ x ∈ Set.Ioo a b, |f x - g x| < ε x := fun x hx ↦
    (hg_Ioo hx ▸ hg₀_est x hx).trans_le (min_le_left _ _)
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    have hend : ∀ {c : ℝ} (hc_mem : c ∈ Set.Icc a b) (hgc : g c = f c)
        (hbd : ∀ y ∈ Set.Ioo a b, |f y - g y| < dist y c),
        ContinuousWithinAt g (Set.Icc a b) c := fun {c} hc_mem hgc hbd ↦ by
      rw [Metric.continuousWithinAt_iff]
      intro r hr
      obtain ⟨δ, hδ, hf_δ⟩ :=
        Metric.continuousWithinAt_iff.mp (hf_cont c hc_mem) (r / 2) (half_pos hr)
      refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), fun y hy hy_dist ↦ ?_⟩
      have hf1 : dist (f y) (f c) < r / 2 := hf_δ hy (hy_dist.trans_le (min_le_left _ _))
      rcases eq_or_lt_of_le hy.1 with rfl | hay
      · rw [hga, hgc]; exact hf1.trans (half_lt_self hr)
      · rcases eq_or_lt_of_le hy.2 with rfl | hyb
        · rw [hgb, hgc]; exact hf1.trans (half_lt_self hr)
        · have hg1 : dist (g y) (f y) < r / 2 := by
            rw [Real.dist_eq, abs_sub_comm]
            exact (hbd y ⟨hay, hyb⟩).trans (hy_dist.trans_le (min_le_right _ _))
          rw [hgc]; exact (dist_triangle _ (f y) _).trans_lt (by linarith)
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · refine hend ⟨le_rfl, hab.le⟩ hga fun y hy ↦ (hg_Ioo hy ▸ hg₀_est y hy).trans_le ?_
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · refine hend ⟨hab.le, le_rfl⟩ hgb fun y hy ↦ (hg_Ioo hy ▸ hg₀_est y hy).trans_le ?_
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hy.2)]
        exact (min_le_right _ _).trans (min_le_right _ _)
      · exact ((hg_cd.contDiffWithinAt ⟨hax, hxb⟩).contDiffAt
          (isOpen_Ioo.mem_nhds ⟨hax, hxb⟩)).continuousAt.continuousWithinAt
  have hg_conv : ConvexOn ℝ (Set.Icc a b) g := by
    refine convexOn_of_deriv2_nonneg (convex_Icc a b) hg_cont ?_ ?_ ?_
    · rw [interior_Icc]; exact (hg₀_cd.differentiableOn (by norm_num)).congr hg_Ioo
    · rw [interior_Icc]
      have hd_on : DifferentiableOn ℝ (deriv g₀) (Set.Ioo a b) :=
        (hg₀_cd.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn (by norm_num)
      exact fun x hx ↦ deriv_differentiableWithinAt_of_eventuallyEq
        ((hd_on x hx).differentiableAt (isOpen_Ioo.mem_nhds hx))
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hg_Ioo)
    · rw [interior_Icc]
      exact fun x hx ↦ deriv2_nonneg_of_eventuallyEq hx isOpen_Ioo
        (fun z hz ↦ (hg₀_cd.differentiableOn (by norm_num) z hz).differentiableAt
          (isOpen_Ioo.mem_nhds hz))
        hg₀_conv (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hg_Ioo)
  have hg_vol : MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ g x} < ENNReal.ofReal ε₀ := by
    rwa [show {x ∈ Set.Ioo a b | f x ≠ g x} = {x ∈ Set.Ioo a b | f x ≠ g₀ x} by
      ext x; exact ⟨fun ⟨hx, hne⟩ ↦ ⟨hx, hg_Ioo hx ▸ hne⟩, fun ⟨hx, hne⟩ ↦ ⟨hx, hg_Ioo hx ▸ hne⟩⟩]
  exact ⟨g, hg_cont, hg_cd, hg_conv, hga, hgb, hg_vol, hg_est⟩

/-- **Boundary continuity and endpoint preservation on compact intervals** (constant uniform
bound): if `a < b` and `f : ℝ → ℝ` is convex on `Set.Ioo a b` and continuous on `Set.Icc a b`, then
for any `ε₀ > 0` and `η > 0` there exists `g : ℝ → ℝ` continuous on `Set.Icc a b`, $C^2$ on
`Set.Ioo a b`, and convex on `Set.Icc a b` such that `g a = f a`, `g b = f b`,
`MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ g x} < ENNReal.ofReal ε₀`, and
`|f x - g x| < η` for all `x ∈ Set.Icc a b`. -/
theorem theoremT3_continuousOn_Icc_const
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ioo a b) f) (hf_cont : ContinuousOn f (Set.Icc a b))
    {ε₀ η : ℝ} (hε₀ : 0 < ε₀) (hη : 0 < η) :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Icc a b) ∧ ContDiffOn ℝ 2 g (Set.Ioo a b) ∧
      ConvexOn ℝ (Set.Icc a b) g ∧ g a = f a ∧ g b = f b ∧
      MeasureTheory.volume {x ∈ Set.Ioo a b | f x ≠ g x} < ENNReal.ofReal ε₀ ∧
      ∀ x ∈ Set.Icc a b, |f x - g x| < η := by
  obtain ⟨g, hcont, hcd, hconv, hga, hgb, hvol, hest⟩ :=
    theoremT3_continuousOn_Icc hab hf_conv hf_cont hε₀
      (continuousOn_const (c := η)) (fun _ _ ↦ hη)
  refine ⟨g, hcont, hcd, hconv, hga, hgb, hvol, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simpa [hga] using hη
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · simpa [hgb] using hη
    · exact hest x ⟨hax, hxb⟩

/-! ### 3. Higher-Dimensional Obstruction Conjecture and `n = 1` Sharpness -/

/-- Characterization of the higher-dimensional convex $C^2$-Lusin obstruction conjecture
(`Convex.C2LusinBallObstructionConjecture`): for every `n ≥ 2`, there exist a convex function `f`
on `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1` and `m > 0` such that every convex $C^2$
function `g` on `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1` differs from `f` on a subset of
Lebesgue measure at least `ENNReal.ofReal m`. -/
theorem higherDimC2LusinConjecture_iff :
    Convex.C2LusinBallObstructionConjecture ↔
      ∀ n : ℕ, 2 ≤ n →
        ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℝ),
          0 < m ∧ ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) f ∧
          ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
            ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) g →
            ContDiffOn ℝ 2 g (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
            ENNReal.ofReal m ≤
              MeasureTheory.volume
                {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | f x ≠ g x} :=
  Convex.c2LusinBallObstructionConjecture_iff

private noncomputable def euclidFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]; rfl

private lemma mem_ball_finOne_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔
      euclidFinOneEquiv x ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, ← euclidFinOneEquiv.norm_map, Real.norm_eq_abs,
    abs_lt, Set.mem_Ioo]

private lemma symm_mem_ball_finOne_iff (t : ℝ) :
    euclidFinOneEquiv.symm t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔
      t ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [mem_ball_finOne_iff, euclidFinOneEquiv.apply_symm_apply]

/-- **One-dimensional sharpness of `Convex.C2LusinBallObstructionConjecture`**: for `n = 1` on
`Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1`, no Lusin obstruction exists—every convex function
`f` on the open unit ball can be approximated by a convex $C^2$ function `g` agreeing outside a
set of Lebesgue measure strictly less than `ENNReal.ofReal m` for any `m > 0`. -/
theorem not_c2LusinBallObstruction_one
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) f)
    {m : ℝ} (hm : 0 < m) :
    ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ,
      ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) g ∧
      ContDiffOn ℝ 2 g (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      MeasureTheory.volume
        {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | f x ≠ g x} < ENNReal.ofReal m := by
  let e := euclidFinOneEquiv
  let f₀ : ℝ → ℝ := f ∘ e.symm
  have hf₀ : ConvexOn ℝ (Real.eIoo ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)) f₀ := by
    rw [Real.eIoo_coe_coe]
    convert hf.comp_linearMap e.symm.toLinearMap using 1
    ext t; exact (symm_mem_ball_finOne_iff t).symm
  obtain ⟨g₀, hg₀_cd, hg₀_conv, hg₀_vol, _⟩ :=
    theoremT3 (EReal.coe_lt_coe (by norm_num : (-1 : ℝ) < 1)) hf₀ hm continuousOn_const
      (fun _ _ ↦ zero_lt_one)
  rw [Real.eIoo_coe_coe] at hg₀_cd hg₀_conv hg₀_vol
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := g₀ ∘ e
  have hg_conv : ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) g := by
    convert hg₀_conv.comp_linearMap e.toLinearMap using 1
    ext x; exact mem_ball_finOne_iff x
  have hg_cd : ContDiffOn ℝ 2 g (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    hg₀_cd.comp e.toContinuousLinearEquiv.contDiff.contDiffOn
      (fun x hx ↦ (mem_ball_finOne_iff x).mp hx)
  let S : Set ℝ := {t ∈ Set.Ioo (-1 : ℝ) 1 | f₀ t ≠ g₀ t}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ⟨htU, hne⟩
    have hf₀_Ioo : ConvexOn ℝ (Set.Ioo (-1 : ℝ) 1) f₀ := by simpa only [Real.eIoo_coe_coe] using hf₀
    have hf₀_at : ContinuousAt f₀ t :=
      (ConvexOn.continuousOn isOpen_Ioo hf₀_Ioo t htU).continuousAt (isOpen_Ioo.mem_nhds htU)
    have hg₀_at : ContinuousAt g₀ t :=
      (hg₀_cd.continuousOn t htU).continuousAt (isOpen_Ioo.mem_nhds htU)
    filter_upwards [isOpen_Ioo.mem_nhds htU,
      (hf₀_at.sub hg₀_at).eventually_ne (sub_ne_zero.mpr hne)] with z hzU hzne
    exact ⟨hzU, sub_ne_zero.mp hzne⟩
  have hpre_S : e ⁻¹' S = {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | f x ≠ g x} := by
    ext x
    dsimp only [S, f₀, g, e]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_ball_finOne_iff, Function.comp_apply,
      euclidFinOneEquiv.symm_apply_apply]
  have hvol_eq : MeasureTheory.volume
      {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | f x ≠ g x} = MeasureTheory.volume S := by
    rw [← hpre_S]
    exact e.measurePreserving.measure_preimage hS_open.measurableSet.nullMeasurableSet
  exact ⟨g, hg_conv, hg_cd, hvol_eq ▸ hg₀_vol⟩

/-- Conditional obstruction extraction: assuming `Convex.C2LusinBallObstructionConjecture`, for
every dimension `n ≥ 2` there exist a convex function `f` on
`Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1` and `m > 0` such that every convex $C^2$ function
`g` on `Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1` satisfies
`ENNReal.ofReal m ≤`
`MeasureTheory.volume {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | f x ≠ g x}`. -/
theorem exists_c2LusinObstruction_of_conjecture
    (hConj : Convex.C2LusinBallObstructionConjecture) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℝ),
      0 < m ∧ ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) f ∧
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
        ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) g →
        ContDiffOn ℝ 2 g (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
        ENNReal.ofReal m ≤
          MeasureTheory.volume {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 | f x ≠ g x} :=
  (Convex.c2LusinBallObstructionConjecture_iff.mp hConj) n hn

/-! ### 4. Concrete Non-Vacuity Benchmarks -/

/-- Non-vacuity benchmark for `theoremT3`: approximates the non-differentiable convex function
`fun x : ℝ ↦ |x|` on `Real.eIoo ⊥ ⊤` against the decaying continuous gauge
`fun x : ℝ ↦ 1 / (1 + x ^ 2)`. -/
theorem theoremT3_nonvacuity :
    ∃ g : ℝ → ℝ,
      ContDiffOn ℝ 2 g (Real.eIoo ⊥ ⊤) ∧ ConvexOn ℝ (Real.eIoo ⊥ ⊤) g ∧
      MeasureTheory.volume {x ∈ Real.eIoo ⊥ ⊤ | |x| ≠ g x} < ENNReal.ofReal 1 ∧
      ∀ x ∈ Real.eIoo ⊥ ⊤, |(|x|) - g x| < 1 / (1 + x ^ 2) :=
  theoremT3 bot_lt_top
    ((convexOn_norm (Real.ordConnected_eIoo ⊥ ⊤).convex).congr fun x _ ↦ Real.norm_eq_abs x)
    zero_lt_one
    (continuousOn_const.div (continuousOn_const.add (continuousOn_pow 2))
      (fun x _ ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x))))
    (fun _ _ ↦ by positivity)

/-- Non-vacuity benchmark for `theoremT3_subtype`: approximates `fun x ↦ |x.1|` on the subtype
`{x : ℝ // x ∈ Real.eIoo (-1 : EReal) 1}` against the boundary-vanishing continuous gauge
`fun x ↦ 1 - x.1 ^ 2`. -/
theorem theoremT3_subtype_nonvacuity :
    ∃ g : {x : ℝ // x ∈ Real.eIoo (-1 : EReal) 1} → ℝ,
      ContDiffOn ℝ 2 (Function.extend Subtype.val g 0) (Real.eIoo (-1 : EReal) 1) ∧
      (∀ (x y : {x : ℝ // x ∈ Real.eIoo (-1 : EReal) 1}) {u v : ℝ}
        (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1),
        g ⟨u * x.1 + v * y.1,
          (Real.ordConnected_eIoo (-1 : EReal) 1).convex x.2 y.2 hu hv huv⟩ ≤
          u * g x + v * g y) ∧
      MeasureTheory.volume (Subtype.val ''
        {x : {x : ℝ // x ∈ Real.eIoo (-1 : EReal) 1} | |x.1| ≠ g x}) <
        ENNReal.ofReal (1 / 2) ∧
      ∀ x : {x : ℝ // x ∈ Real.eIoo (-1 : EReal) 1},
        |(|x.1|) - g x| < 1 - x.1 ^ 2 := by
  refine theoremT3_subtype (EReal.coe_lt_coe (by norm_num)) (fun x y u v hu hv huv ↦ ?_)
    (by norm_num) (continuous_const.sub (continuous_subtype_val.pow 2)) fun x ↦ ?_
  · simpa only [Real.norm_eq_abs, smul_eq_mul] using
      (convexOn_norm convex_univ).2 (Set.mem_univ x.1) (Set.mem_univ y.1) hu hv huv
  · obtain ⟨hx1, hx2⟩ := (Real.mem_eIoo).mp x.2
    have hlt1 : (-1 : ℝ) < x.1 := EReal.coe_lt_coe_iff.mp (by simpa using hx1)
    have hlt2 : x.1 < (1 : ℝ) := EReal.coe_lt_coe_iff.mp (by simpa using hx2)
    nlinarith

/-- Non-vacuity benchmark for `theoremT3_continuousOn_Icc`: approximates `fun x : ℝ ↦ |x - 1|` on
`Set.Icc 0 2` with boundary-vanishing continuous gauge `fun x ↦ x * (2 - x) / 4`, preserving
`g 0 = 1` and `g 2 = 1`. -/
theorem theoremT3_continuousOn_Icc_nonvacuity :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Icc 0 2) ∧ ContDiffOn ℝ 2 g (Set.Ioo 0 2) ∧
      ConvexOn ℝ (Set.Icc 0 2) g ∧ g 0 = 1 ∧ g 2 = 1 ∧
      MeasureTheory.volume {x ∈ Set.Ioo 0 2 | |x - 1| ≠ g x} < ENNReal.ofReal (1 / 2) ∧
      ∀ x ∈ Set.Ioo 0 2, |(|x - 1|) - g x| < x * (2 - x) / 4 := by
  have hconv : ConvexOn ℝ (Set.Ioo (0 : ℝ) 2) (fun x : ℝ ↦ |x - 1|) := by
    refine ((convexOn_norm (convex_Ioo (-1 : ℝ) 1)).comp_affineMap
      (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (1 : ℝ)) |>.subset ?_ (convex_Ioo 0 2)).congr
      fun x _ ↦ Real.norm_eq_abs (x - 1)
    intro x hx
    exact ⟨by change -1 < x - 1; linarith [hx.1], by change x - 1 < 1; linarith [hx.2]⟩
  obtain ⟨g, h1, h2, h3, h4, h5, h6, h7⟩ :=
    theoremT3_continuousOn_Icc (by norm_num : (0 : ℝ) < 2) hconv
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
      (by norm_num : (0 : ℝ) < 1 / 2)
      (ε := fun x ↦ x * (2 - x) / 4) (by fun_prop)
      (fun x hx ↦ div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (by norm_num))
  exact ⟨g, h1, h2, h3, by rw [h4]; norm_num, by rw [h5]; norm_num, h6, h7⟩

end Papers.arxiv_2505_22975
