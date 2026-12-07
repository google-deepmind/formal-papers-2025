/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Werner, Jochen Schmid, Lorenz T.
   Biegler, Michael Bortz, "An equation-based batch distillation simulation to evaluate the
   effect of multiplicities in thermodynamic activity coefficients", arXiv:2506.21483v1,
   https://arxiv.org/abs/2506.21483v1, DOI: https://doi.org/10.1016/j.fluid.2025.114465. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2506_21483.Conservation
public import Papers.arxiv_2506_21483.Thermodynamics
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary NRTL Reduction, Ternary Leakage, Deviation Metrics, and Physical Regularity

Formalization of binary submixture NRTL reduction (`(1136)-(1144)`), ternary edge invariance and
boundary/interior leakage (`L975-L1002`), least-squares parameter-estimation and simplex/trajectory
deviation metrics (`(781)`, `(914)`, `(919)`, `(1019)`, `(1027)`), and physical heat-capacity and
enthalpy regularity criteria on `realColumnLaws` (`(1537)-(1540)`, `(1751)-(1760)`).

## Main declarations

* `Papers.arxiv_2506_21483.mem_segment_pi_single_iff`,
  `Papers.arxiv_2506_21483.binary_stdSimplex_subset_segment`: characterization of binary
  submixture edges `segment ℝ (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))` and collapse of the
  binary standard simplex (`(800)`, `(1136)`, `L975`).
* `Papers.arxiv_2506_21483.nrtlLogGamma_eq_on_segment`,
  `Papers.arxiv_2506_21483.nrtlGamma_eq_on_segment`: multicomponent NRTL reduction on binary
  edges (`(1142)-(1144)`).
* `Papers.arxiv_2506_21483.ternary_edge_invariance_and_leakage`: ternary edge invariance on
  `(1)-(3)`, boundary leakage on `(2)-(3)`, and strict interior leakage (`L984`, `L1002`).
* `Papers.arxiv_2506_21483.nrtlEstimationObj`,
  `Papers.arxiv_2506_21483.nrtlEstimationObj_nonneg`,
  `Papers.arxiv_2506_21483.nrtlEstimationObj_self`,
  `Papers.arxiv_2506_21483.nrtlEstimationObj_eq_zero_of_pair_eq`,
  `Papers.arxiv_2506_21483.worstTrajDev`,
  `Papers.arxiv_2506_21483.le_worstTrajDev`,
  `Papers.arxiv_2506_21483.simplexMeanDev`,
  `Papers.arxiv_2506_21483.simplexWorstDev`,
  `Papers.arxiv_2506_21483.le_simplexWorstDev`,
  `Papers.arxiv_2506_21483.simplexMeanDev_le_simplexWorstDev`: parameter-estimation and
  trajectory/simplex deviation metrics (`(781)`, `(914)`, `(919)`, `(1019)`, `(1027)`).
* `Papers.arxiv_2506_21483.partialThl_realColumnLaws_eq`,
  `Papers.arxiv_2506_21483.partialThl_pos_of_dipprCp_pos`,
  `Papers.arxiv_2506_21483.phaseEnthalpyDiff_lt_zero_realColumnLaws`: physical regularity criteria
  for `realColumnLaws` (`(1537)-(1540)`, `(1751)-(1760)`).

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Section 3 (`(781)-(1032)`),
  Appendix A.1 (`(1133)-(1146)`), Appendix A.5.1 (`(1536)-(1542)`), and Appendix A.6
  (`(1751)-(1760)`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open BigOperators

/-! ### 1. Binary NRTL Reduction, Ternary Leakage, and Deviation Metrics -/

section BinaryReductionAndMetrics

/-- Binary submixture edge `segment ℝ (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))` (`(800)`)
coincides with the set of standard-simplex compositions supported on `{i, j}` (`(1136)`). -/
theorem mem_segment_pi_single_iff {C : ℕ} {i j : Fin C} (hij : i ≠ j) {x : Fin C → ℝ} :
    x ∈ segment ℝ (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) ↔
      x ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin C) ↦ (w.weights : Fin C → ℝ)) ∧
        ∀ l, l ≠ i → l ≠ j → x l = 0 := by
  rw [segment_eq_image, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨fun l ↦ ?_, ?_⟩, fun l hli hlj ↦ ?_⟩
    · by_cases hli : l = i
      · subst hli; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          Pi.single_eq_of_ne hij, mul_zero, add_zero]; linarith
      · by_cases hlj : l = j
        · subst hlj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hli,
            Pi.single_eq_same, smul_eq_mul, mul_zero, mul_one, zero_add]; exact ht0
        · simp [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_pi_single']
      norm_num
    · simp [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
  · rintro ⟨⟨hx0, hxsum⟩, hsupp⟩
    refine ⟨x j, ⟨hx0 j, ?_⟩, ?_⟩
    · rw [← hxsum]
      exact Finset.single_le_sum (fun l _ ↦ hx0 l) (Finset.mem_univ j)
    · have hxi : x i + x j = 1 := by
        have h1 := hxsum
        rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) x
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.sum_eq_zero fun l hl ↦
            hsupp l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              (Finset.mem_erase.mp hl).1] at h1
        linarith
      ext k
      by_cases hki : k = i
      · subst hki; simp [Pi.single_eq_of_ne hij]; linarith
      · by_cases hkj : k = j
        · subst hkj; simp [Pi.single_eq_of_ne hki]
        · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, hsupp k hki hkj]

private lemma nrtlPair_eq_on_submixture {C : ℕ} {i j : Fin C}
    {θ₁ θ₂ : NrtlParams C} {α₁ α₂ : Fin C → Fin C → ℝ}
    (ha_ij : θ₁.a i j = θ₂.a i j) (hb_ij : θ₁.b i j = θ₂.b i j)
    (ha_ji : θ₁.a j i = θ₂.a j i) (hb_ji : θ₁.b j i = θ₂.b j i)
    (hα_ij : α₁ i j = α₂ i j) (hα_ji : α₁ j i = α₂ j i) (T : ℝ)
    {r s : Fin C} (hr : r = i ∨ r = j) (hs : s = i ∨ s = j) :
    nrtlTau θ₁ r s T = nrtlTau θ₂ r s T ∧ nrtlG θ₁ α₁ r s T = nrtlG θ₂ α₂ r s T := by
  have htau : nrtlTau θ₁ r s T = nrtlTau θ₂ r s T := by
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp [nrtlTau_def, ha_ij, hb_ij, ha_ji, hb_ji]
  refine ⟨htau, ?_⟩
  rw [nrtlG_def, nrtlG_def, htau]
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [hα_ij, hα_ji]

/-- Along `segment ℝ (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))`, `nrtlLogGamma` for
`k ∈ {i, j}` depends only on `{i, j}` parameters (`(1142)-(1144)`). -/
theorem nrtlLogGamma_eq_on_segment {C : ℕ} {i j : Fin C} (hij : i ≠ j)
    {θ₁ θ₂ : NrtlParams C} {α₁ α₂ : Fin C → Fin C → ℝ}
    (ha_ij : θ₁.a i j = θ₂.a i j) (hb_ij : θ₁.b i j = θ₂.b i j)
    (ha_ji : θ₁.a j i = θ₂.a j i) (hb_ji : θ₁.b j i = θ₂.b j i)
    (hα_ij : α₁ i j = α₂ i j) (hα_ji : α₁ j i = α₂ j i)
    {k : Fin C} (hk : k = i ∨ k = j) (T : ℝ) {x : Fin C → ℝ}
    (hx : x ∈ segment ℝ (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))) :
    nrtlLogGamma θ₁ α₁ k T x = nrtlLogGamma θ₂ α₂ k T x := by
  have hsupp : ∀ l, l ≠ i → l ≠ j → x l = 0 :=
    ((mem_segment_pi_single_iff hij).mp hx).2
  have hpair := fun {r s : Fin C} (hr : r = i ∨ r = j) (hs : s = i ∨ s = j) ↦
    nrtlPair_eq_on_submixture ha_ij hb_ij ha_ji hb_ji hα_ij hα_ji T hr hs
  have hnumEq : ∀ {s : Fin C}, (s = i ∨ s = j) →
      (∑ r : Fin C, x r * nrtlTau θ₁ r s T * nrtlG θ₁ α₁ r s T) =
        ∑ r : Fin C, x r * nrtlTau θ₂ r s T * nrtlG θ₂ α₂ r s T := fun hs ↦
    Finset.sum_congr rfl fun r _ ↦ by
      by_cases hr : r = i ∨ r = j
      · obtain ⟨ht, hg⟩ := hpair hr hs; rw [ht, hg]
      · push Not at hr; rw [hsupp r hr.1 hr.2]; ring
  have hdenEq : ∀ {s : Fin C}, (s = i ∨ s = j) →
      (∑ r : Fin C, x r * nrtlG θ₁ α₁ r s T) = ∑ r : Fin C, x r * nrtlG θ₂ α₂ r s T := fun hs ↦
    Finset.sum_congr rfl fun r _ ↦ by
      by_cases hr : r = i ∨ r = j
      · rw [(hpair hr hs).2]
      · push Not at hr; rw [hsupp r hr.1 hr.2]; ring
  rw [nrtlLogGamma_def, nrtlLogGamma_def, hnumEq hk, hdenEq hk]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s = i ∨ s = j
  · obtain ⟨ht, hg⟩ := hpair hk hs; rw [ht, hg, hdenEq hs, hnumEq hs]
  · push Not at hs; rw [hsupp s hs.1 hs.2]; ring

/-- Multicomponent NRTL binary-edge reduction (`(1142)-(1144)`). -/
theorem nrtlGamma_eq_on_segment {C : ℕ} {i j : Fin C} (hij : i ≠ j)
    {θ₁ θ₂ : NrtlParams C} {α₁ α₂ : Fin C → Fin C → ℝ}
    (ha_ij : θ₁.a i j = θ₂.a i j) (hb_ij : θ₁.b i j = θ₂.b i j)
    (ha_ji : θ₁.a j i = θ₂.a j i) (hb_ji : θ₁.b j i = θ₂.b j i)
    (hα_ij : α₁ i j = α₂ i j) (hα_ji : α₁ j i = α₂ j i)
    {k : Fin C} (hk : k = i ∨ k = j) (T : ℝ) {x : Fin C → ℝ}
    (hx : x ∈ segment ℝ (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))) :
    nrtlGamma θ₁ α₁ k T x = nrtlGamma θ₂ α₂ k T x := by
  rw [nrtlGamma_def, nrtlGamma_def,
    nrtlLogGamma_eq_on_segment hij ha_ij hb_ij ha_ji hb_ji hα_ij hα_ji hk T hx]

/-- For binary mixtures (`C = 2`), every composition in the standard simplex lies on the binary
segment `segment ℝ (Pi.single (0 : Fin 2) 1) (Pi.single (1 : Fin 2) 1)` (`L975`). -/
theorem binary_stdSimplex_subset_segment {x : Fin 2 → ℝ}
    (hx : x ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) :
    x ∈ segment ℝ (Pi.single (0 : Fin 2) (1 : ℝ)) (Pi.single (1 : Fin 2) (1 : ℝ)) := by
  rw [mem_segment_pi_single_iff (by decide)]
  exact ⟨hx, fun l _ _ ↦ by fin_cases l <;> contradiction⟩

/-- Ternary NRTL edge invariance on `(1)-(3)`, boundary leakage on `(2)-(3)`, and strict
interior leakage (`L984`, `L1002`). -/
theorem ternary_edge_invariance_and_leakage (α : Fin 3 → Fin 3 → ℝ) :
    (∀ (θref θalt : NrtlParams 3), (∀ r s : Fin 3, (r, s) ≠ (0, 1) → (r, s) ≠ (1, 0) →
        θref.a r s = θalt.a r s ∧ θref.b r s = θalt.b r s) →
      ∀ T : ℝ, ∀ x ∈ segment ℝ (Pi.single (0 : Fin 3) (1 : ℝ)) (Pi.single (2 : Fin 3) (1 : ℝ)),
        nrtlGamma θref α 0 T x = nrtlGamma θalt α 0 T x) ∧
    (∃ (θref θalt : NrtlParams 3) (T : ℝ) (x : Fin 3 → ℝ),
      0 < T ∧
      x ∈ segment ℝ (Pi.single (1 : Fin 3) (1 : ℝ)) (Pi.single (2 : Fin 3) (1 : ℝ)) ∧
      x 0 = 0 ∧
      (∀ r s : Fin 3, (r, s) ≠ (0, 1) → (r, s) ≠ (1, 0) →
        θref.a r s = θalt.a r s ∧ θref.b r s = θalt.b r s) ∧
      nrtlGamma θref α 0 T x ≠ nrtlGamma θalt α 0 T x) ∧
    (∃ (θref θalt : NrtlParams 3) (T : ℝ) (x : Fin 3 → ℝ),
      0 < T ∧
      x ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin 3) ↦ (w.weights : Fin 3 → ℝ)) ∧
      (∀ i : Fin 3, 0 < x i) ∧
      (∀ r s : Fin 3, (r, s) ≠ (0, 1) → (r, s) ≠ (1, 0) →
        θref.a r s = θalt.a r s ∧ θref.b r s = θalt.b r s) ∧
      nrtlGamma θref α 0 T x ≠ nrtlGamma θalt α 0 T x) := by
  let θref : NrtlParams 3 := ⟨fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  let θalt : NrtlParams 3 :=
    ⟨fun r s ↦ if (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) then 1 else 0, fun _ _ ↦ 0⟩
  have hAgree : ∀ r s : Fin 3, (r, s) ≠ (0, 1) → (r, s) ≠ (1, 0) →
      θref.a r s = θalt.a r s ∧ θref.b r s = θalt.b r s := by
    intro r s h01 h10
    have hne : ¬ ((r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> contradiction
    simp [θref, θalt, hne]
  have hrefZero : ∀ x : Fin 3 → ℝ, nrtlLogGamma θref α 0 1 x = 0 := fun x ↦ by
    have ht0 : ∀ r s : Fin 3, nrtlTau θref r s 1 = 0 := fun r s ↦ by
      rw [nrtlTau_def]; split_ifs <;> simp [θref]
    simp [nrtlLogGamma_def, ht0]
  have ht10 : nrtlTau θalt 1 0 1 = 1 := by rw [nrtlTau_of_ne _ (by decide)]; simp [θalt]
  have ht01 : nrtlTau θalt 0 1 1 = 1 := by rw [nrtlTau_of_ne _ (by decide)]; simp [θalt]
  have ht02 : nrtlTau θalt 0 2 1 = 0 := by rw [nrtlTau_of_ne _ (by decide)]; simp [θalt]
  have ht20 : nrtlTau θalt 2 0 1 = 0 := by rw [nrtlTau_of_ne _ (by decide)]; simp [θalt]
  have ht12 : nrtlTau θalt 1 2 1 = 0 := by rw [nrtlTau_of_ne _ (by decide)]; simp [θalt]
  have ht21 : nrtlTau θalt 2 1 1 = 0 := by rw [nrtlTau_of_ne _ (by decide)]; simp [θalt]
  have hg10 : 0 < nrtlG θalt α 1 0 1 := nrtlG_pos θalt α 1 0 1
  have hg20 : 0 < nrtlG θalt α 2 0 1 := nrtlG_pos θalt α 2 0 1
  have hg01 : 0 < nrtlG θalt α 0 1 1 := nrtlG_pos θalt α 0 1 1
  have hg21 : 0 < nrtlG θalt α 2 1 1 := nrtlG_pos θalt α 2 1 1
  refine ⟨fun θ₁ θ₂ hagree T x hx ↦ ?_, ?_, ?_⟩
  · have h02 := hagree 0 2 (by decide) (by decide)
    have h20 := hagree 2 0 (by decide) (by decide)
    exact nrtlGamma_eq_on_segment (by decide) h02.1 h02.2 h20.1 h20.2 rfl rfl (Or.inl rfl) T hx
  · let xEdge : Fin 3 → ℝ :=
      (1 - (1 / 2 : ℝ)) • Pi.single (1 : Fin 3) (1 : ℝ) +
        (1 / 2 : ℝ) • Pi.single (2 : Fin 3) (1 : ℝ)
    have hxEdgeMem : xEdge ∈
        segment ℝ (Pi.single (1 : Fin 3) (1 : ℝ)) (Pi.single (2 : Fin 3) (1 : ℝ)) := by
      rw [segment_eq_image]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    refine ⟨θref, θalt, 1, xEdge, one_pos, hxEdgeMem, by simp [xEdge], hAgree, ?_⟩
    have hx0 : xEdge 0 = 0 := by simp [xEdge]
    have hx1 : xEdge 1 = 1 / 2 := by simp [xEdge]; norm_num
    have hx2 : xEdge 2 = 1 / 2 := by simp [xEdge]
    have hterm1 : 0 < (∑ j : Fin 3, xEdge j * nrtlTau θalt j 0 1 * nrtlG θalt α j 0 1) /
        (∑ k : Fin 3, xEdge k * nrtlG θalt α k 0 1) := by
      simp only [Fin.sum_univ_three, hx0, hx1, hx2, ht10, ht20]
      exact div_pos (by nlinarith) (by nlinarith)
    have hterm2 : 0 < ∑ j : Fin 3, (xEdge j * nrtlG θalt α 0 j 1 / (∑ k : Fin 3,
        xEdge k * nrtlG θalt α k j 1)) * (nrtlTau θalt 0 j 1 - (∑ m : Fin 3,
        xEdge m * nrtlTau θalt m j 1 * nrtlG θalt α m j 1) / (∑ k : Fin 3,
        xEdge k * nrtlG θalt α k j 1)) := by
      simp only [Fin.sum_univ_three, hx0, hx1, hx2, ht01, ht02, ht12, ht21,
        nrtlTau_self, nrtlG_self, zero_mul, zero_div, sub_zero, mul_zero, add_zero, zero_add]
      exact mul_pos (div_pos (mul_pos (by norm_num) hg01) (by nlinarith)) one_pos
    rw [nrtlGamma_def, nrtlGamma_def, hrefZero xEdge, Real.exp_zero]
    exact (Real.one_lt_exp_iff.mpr (by rw [nrtlLogGamma_def]; exact add_pos hterm1 hterm2)).ne
  · let xInt : Fin 3 → ℝ := fun _ ↦ 1 / 3
    have hxIntMem : xInt ∈
        Set.range (fun w : Convexity.StdSimplex ℝ (Fin 3) ↦ (w.weights : Fin 3 → ℝ)) := by
      rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
      refine ⟨fun _ ↦ by norm_num [xInt], ?_⟩
      rw [Fin.sum_univ_three]
      norm_num [xInt]
    refine ⟨θref, θalt, 1, xInt, one_pos, hxIntMem, fun _ ↦ by norm_num [xInt], hAgree, ?_⟩
    set g10 : ℝ := nrtlG θalt α 1 0 1
    set g20 : ℝ := nrtlG θalt α 2 0 1
    set g01 : ℝ := nrtlG θalt α 0 1 1
    set g21 : ℝ := nrtlG θalt α 2 1 1
    have hden0Pos : 0 < (1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * g10 + (1 / 3 : ℝ) * g20 := by
      nlinarith [hg10, hg20]
    have hden1Pos : 0 < (1 / 3 : ℝ) * g01 + (1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * g21 := by
      nlinarith [hg01, hg21]
    have h01Part :
        0 < ((1 / 3 : ℝ) * g10) / ((1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * g10 + (1 / 3 : ℝ) * g20) +
          ((1 / 3 : ℝ) * 1 / ((1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * g10 + (1 / 3 : ℝ) * g20)) *
            (0 - ((1 / 3 : ℝ) * g10) /
              ((1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * g10 + (1 / 3 : ℝ) * g20)) := by
      have hnum :
          0 < g10 * (g10 + g20) := by nlinarith [hg10, hg20]
      have hsub :
          ((1 / 3 : ℝ) * g10) / ((1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * g10 + (1 / 3 : ℝ) * g20) +
            ((1 / 3 : ℝ) * 1 / ((1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * g10 + (1 / 3 : ℝ) * g20)) *
              (0 - ((1 / 3 : ℝ) * g10) /
                ((1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * g10 + (1 / 3 : ℝ) * g20)) =
            (g10 * (g10 + g20)) / (1 + g10 + g20) ^ 2 := by
        have hden' : (1 : ℝ) + g10 + g20 ≠ 0 := by nlinarith [hg10, hg20]
        field_simp
        ring
      rw [hsub]
      exact div_pos hnum (sq_pos_of_pos (by nlinarith [hg10, hg20]))
    have h1Part :
        0 < ((1 / 3 : ℝ) * g01 / ((1 / 3 : ℝ) * g01 + (1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * g21)) *
          (1 - ((1 / 3 : ℝ) * g01) /
            ((1 / 3 : ℝ) * g01 + (1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * g21)) := by
      have hfacPos : 0 < 1 - ((1 / 3 : ℝ) * g01) /
          ((1 / 3 : ℝ) * g01 + (1 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * g21) := by
        rw [sub_pos, div_lt_one hden1Pos]
        nlinarith [hg01, hg21]
      exact mul_pos (div_pos (by nlinarith [hg01]) hden1Pos) hfacPos
    have hlogPos : 0 < nrtlLogGamma θalt α 0 1 xInt := by
      rw [nrtlLogGamma_def]
      simp only [Fin.sum_univ_three, xInt, ht10, ht20, ht01, ht02, ht12, ht21,
        nrtlTau_self, nrtlG_self, mul_one, mul_zero, zero_mul, add_zero, zero_add, zero_div,
        sub_zero]
      linarith
    rw [nrtlGamma_def, nrtlGamma_def, hrefZero xInt, Real.exp_zero]
    exact (Real.one_lt_exp_iff.mpr hlogPos).ne

/-- Least-squares NRTL binary parameter estimation objective (`(781)`). Intended for `1 ≤ n`. -/
@[expose] noncomputable def nrtlEstimationObj {C : ℕ} (n : ℕ) (i j : Fin C)
    (θ θRef : NrtlParams C) (α : Fin C → Fin C → ℝ) (T : Fin (n + 1) → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin (n + 1), ∑ k ∈ ({i, j} : Finset (Fin C)),
    (nrtlLogGamma θ α k (T l) (((l.val : ℝ) / (n : ℝ)) • Pi.single i (1 : ℝ) +
        (1 - (l.val : ℝ) / (n : ℝ)) • Pi.single j (1 : ℝ)) -
      nrtlLogGamma θRef α k (T l) (((l.val : ℝ) / (n : ℝ)) • Pi.single i (1 : ℝ) +
        (1 - (l.val : ℝ) / (n : ℝ)) • Pi.single j (1 : ℝ))) ^ 2

lemma nrtlEstimationObj_def {C : ℕ} (n : ℕ) (i j : Fin C) (θ θRef : NrtlParams C)
    (α : Fin C → Fin C → ℝ) (T : Fin (n + 1) → ℝ) :
    nrtlEstimationObj n i j θ θRef α T =
      (1 / (n : ℝ)) * ∑ l : Fin (n + 1), ∑ k ∈ ({i, j} : Finset (Fin C)),
        (nrtlLogGamma θ α k (T l) (((l.val : ℝ) / (n : ℝ)) • Pi.single i (1 : ℝ) +
            (1 - (l.val : ℝ) / (n : ℝ)) • Pi.single j (1 : ℝ)) -
          nrtlLogGamma θRef α k (T l) (((l.val : ℝ) / (n : ℝ)) • Pi.single i (1 : ℝ) +
            (1 - (l.val : ℝ) / (n : ℝ)) • Pi.single j (1 : ℝ))) ^ 2 := rfl

/-- `nrtlEstimationObj` is non-negative. -/
theorem nrtlEstimationObj_nonneg {C : ℕ} (n : ℕ) (i j : Fin C) (θ θRef : NrtlParams C)
    (α : Fin C → Fin C → ℝ) (T : Fin (n + 1) → ℝ) :
    0 ≤ nrtlEstimationObj n i j θ θRef α T := by
  rw [nrtlEstimationObj_def]
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `nrtlEstimationObj` vanishes identically when `θ = θRef`. -/
theorem nrtlEstimationObj_self {C : ℕ} (n : ℕ) (i j : Fin C) (θ : NrtlParams C)
    (α : Fin C → Fin C → ℝ) (T : Fin (n + 1) → ℝ) :
    nrtlEstimationObj n i j θ θ α T = 0 := by simp [nrtlEstimationObj_def]

/-- `nrtlEstimationObj` vanishes whenever `θ` and `θRef` agree on `{i, j}` (`1 ≤ n`, `i ≠ j`). -/
theorem nrtlEstimationObj_eq_zero_of_pair_eq {C : ℕ} {n : ℕ} (hn : 1 ≤ n) {i j : Fin C}
    (hij : i ≠ j) {θ θRef : NrtlParams C} (α : Fin C → Fin C → ℝ) (T : Fin (n + 1) → ℝ)
    (ha_ij : θ.a i j = θRef.a i j) (hb_ij : θ.b i j = θRef.b i j)
    (ha_ji : θ.a j i = θRef.a j i) (hb_ji : θ.b j i = θRef.b j i) :
    nrtlEstimationObj n i j θ θRef α T = 0 := by
  rw [nrtlEstimationObj_def]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_)
  have htl0 : 0 ≤ (l.val : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htl1 : (l.val : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp l.isLt))
  have hx : ((l.val : ℝ) / (n : ℝ)) • Pi.single i (1 : ℝ) +
      (1 - (l.val : ℝ) / (n : ℝ)) • Pi.single j (1 : ℝ) ∈
      segment ℝ (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
    refine ⟨(l.val : ℝ) / (n : ℝ), 1 - (l.val : ℝ) / (n : ℝ), htl0, sub_nonneg.mpr htl1,
      add_sub_cancel _ _, rfl⟩
  have hki : k = i ∨ k = j := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
  rw [nrtlLogGamma_eq_on_segment hij ha_ij hb_ij ha_ji hb_ji rfl rfl hki (T l) hx, sub_self,
    sq, zero_mul]

/-- Worst-case trajectory deviation `sup_{t ∈ I} |f_{alt}(t) - f_{ref}(t)|` (`(914)`, `(919)`). -/
@[expose] noncomputable def worstTrajDev (fAlt fRef : ℝ → ℝ) (I : Set ℝ) : ℝ :=
  sSup ((fun t ↦ |fAlt t - fRef t|) '' I)

lemma worstTrajDev_def (fAlt fRef : ℝ → ℝ) (I : Set ℝ) :
    worstTrajDev fAlt fRef I = sSup ((fun t ↦ |fAlt t - fRef t|) '' I) := rfl

lemma le_worstTrajDev {fAlt fRef : ℝ → ℝ} {I : Set ℝ}
    (hbdd : BddAbove ((fun t ↦ |fAlt t - fRef t|) '' I)) {t : ℝ} (ht : t ∈ I) :
    |fAlt t - fRef t| ≤ worstTrajDev fAlt fRef I := le_csSup hbdd ⟨t, ht, rfl⟩

/-- Simplex sample mean deviation `(1 / N) ∑_{l=1}^N |f_{ref}(x^l) - f_{alt}(x^l)|` (`(1019)`). -/
@[expose] noncomputable def simplexMeanDev {C N : ℕ} (fRef fAlt : (Fin C → ℝ) → ℝ)
    (samples : Fin N → Fin C → ℝ) : ℝ :=
  (∑ l : Fin N, |fRef (samples l) - fAlt (samples l)|) / (N : ℝ)

lemma simplexMeanDev_def {C N : ℕ} (fRef fAlt : (Fin C → ℝ) → ℝ) (samples : Fin N → Fin C → ℝ) :
    simplexMeanDev fRef fAlt samples =
      (∑ l : Fin N, |fRef (samples l) - fAlt (samples l)|) / (N : ℝ) := rfl

/-- Simplex sample worst-case deviation `max_{l=1..N} |f_{ref}(x^l) - f_{alt}(x^l)|`
(`(1027)`). -/
@[expose] noncomputable def simplexWorstDev {C N : ℕ} (fRef fAlt : (Fin C → ℝ) → ℝ)
    (samples : Fin N → Fin C → ℝ) : ℝ :=
  sSup ((fun l : Fin N ↦ |fRef (samples l) - fAlt (samples l)|) '' Set.univ)

lemma simplexWorstDev_def {C N : ℕ} (fRef fAlt : (Fin C → ℝ) → ℝ) (samples : Fin N → Fin C → ℝ) :
    simplexWorstDev fRef fAlt samples =
      sSup ((fun l : Fin N ↦ |fRef (samples l) - fAlt (samples l)|) '' Set.univ) := rfl

lemma le_simplexWorstDev {C N : ℕ} (fRef fAlt : (Fin C → ℝ) → ℝ) (samples : Fin N → Fin C → ℝ)
    (l : Fin N) : |fRef (samples l) - fAlt (samples l)| ≤ simplexWorstDev fRef fAlt samples :=
  le_csSup (Set.Finite.bddAbove (Set.toFinite _)) ⟨l, Set.mem_univ l, rfl⟩

/-- Mean simplex deviation never exceeds worst-case simplex deviation whenever `0 < N`. -/
theorem simplexMeanDev_le_simplexWorstDev {C N : ℕ} (hN : 0 < N) (fRef fAlt : (Fin C → ℝ) → ℝ)
    (samples : Fin N → Fin C → ℝ) :
    simplexMeanDev fRef fAlt samples ≤ simplexWorstDev fRef fAlt samples := by
  rw [simplexMeanDev_def, div_le_iff₀ (Nat.cast_pos.mpr hN)]
  calc (∑ l : Fin N, |fRef (samples l) - fAlt (samples l)|)
      ≤ ∑ _ : Fin N, simplexWorstDev fRef fAlt samples :=
        Finset.sum_le_sum fun l _ ↦ le_simplexWorstDev fRef fAlt samples l
    _ = simplexWorstDev fRef fAlt samples * (N : ℝ) := by simp [mul_comm]

end BinaryReductionAndMetrics

/-! ### 2. Physical Regularity Criteria on `realColumnLaws` -/

section PhysicalRegularity

/-- Exact heat-capacity formula for `partialThl` on `realColumnLaws` (`L1537`). -/
theorem partialThl_realColumnLaws_eq {C : ℕ} (antoine : Fin C → AntoineParams)
    (nrtl : NrtlParams C) (alpha : Fin C → Fin C → ℝ) (dippr : Fin C → Dippr100Params)
    (Tref Rgas : ℝ) (holdup : LinearHoldupParams) (S : ℕ) (T : ℝ) (x : Fin C → ℝ) :
    partialThl (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S) T x =
      ∑ i : Fin C, x i * dipprCp (dippr i) T := by
  rw [partialThl_def]
  have hderiv : HasDerivAt (fun t ↦ (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup
      S).fhl t x) (∑ i : Fin C, x i * dipprCp (dippr i) T) T := by
    change HasDerivAt (fun t ↦ ∑ i : Fin C, x i * liquidEnthalpy (dippr i) Tref t) _ T
    exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_liquidEnthalpy (dippr i) Tref T).const_mul (x i)
  exact hderiv.deriv

/-- Heat-capacity regularity criterion `(1537)-(1540)`: `partialThl > 0` on
`Convexity.StdSimplex` when `dipprCp ≥ c_{min} > 0`. -/
theorem partialThl_pos_of_dipprCp_pos {C : ℕ} (antoine : Fin C → AntoineParams)
    (nrtl : NrtlParams C) (alpha : Fin C → Fin C → ℝ) (dippr : Fin C → Dippr100Params)
    (Tref Rgas : ℝ) (holdup : LinearHoldupParams) (S : ℕ) {T cMin : ℝ}
    {x : Fin C → ℝ}
    (hx : x ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin C) ↦ (w.weights : Fin C → ℝ)))
    (hcMin : 0 < cMin) (hcp : ∀ i, cMin ≤ dipprCp (dippr i) T) :
    0 < partialThl (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S) T x := by
  obtain ⟨hx0, hxsum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
  rw [partialThl_realColumnLaws_eq]
  have hge : cMin ≤ ∑ i : Fin C, x i * dipprCp (dippr i) T := calc
    cMin = ∑ i : Fin C, x i * cMin := by rw [← Finset.sum_mul, hxsum, one_mul]
    _ ≤ ∑ i : Fin C, x i * dipprCp (dippr i) T :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcp i) (hx0 i)
  exact lt_of_lt_of_le hcMin hge

/-- Enthalpy denominator negativity (`L1751-L1760`) specialized to `realColumnLaws`. -/
theorem phaseEnthalpyDiff_lt_zero_realColumnLaws {C : ℕ} (antoine : Fin C → AntoineParams)
    (nrtl : NrtlParams C) (alpha : Fin C → Fin C → ℝ) (dippr : Fin C → Dippr100Params)
    (Tref Rgas : ℝ) (holdup : LinearHoldupParams) (S : ℕ)
    {y : Fin C → ℝ} {Tcur Tnext : ℝ}
    (hy : y ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin C) ↦ (w.weights : Fin C → ℝ)))
    (hT : Tnext < Tcur)
    (hclPos : ∀ i, ∀ t ∈ Set.Icc Tnext Tcur, 0 < dipprCp (dippr i) t)
    (hhvapPos : ∀ i, 0 < clausiusClapeyronHvap (antoine i) Rgas Tcur) :
    (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhl Tnext y -
      (realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S).fhv Tcur y < 0 :=
  phaseEnthalpyDiff_lt_zero (laws := realColumnLaws antoine nrtl alpha dippr Tref Rgas holdup S)
    (hl := fun i t ↦ liquidEnthalpy (dippr i) Tref t)
    (hv := fun i t ↦ vaporEnthalpy (antoine i) (dippr i) Tref Rgas t)
    (hvap := fun i t ↦ clausiusClapeyronHvap (antoine i) Rgas t)
    (cl := fun i t ↦ dipprCp (dippr i) t) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun i t _ ↦ hasDerivAt_liquidEnthalpy (dippr i) Tref t)
    hy hT (fun i ↦ (continuous_dipprCp (dippr i)).continuousOn) hclPos hhvapPos

end PhysicalRegularity

end Papers.arxiv_2506_21483
