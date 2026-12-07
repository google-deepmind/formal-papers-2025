/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13742.TridiscModelBase
public import TauCeti.Topology.ClusterSet

import PaperLib.Analysis.OperatorDilation.SchurAglerRealization
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Example 10.2 (1)--(3) and Failure of the `C`-Point Property for `(ℂ⁹, v₃)`

Formalizes parts `(1)`--`(3)` of Example 10.2 from Section 10
(`example.tex`; part `(4)` belongs to `DirectionalDeriv.lean`) and
the failure of the `C`-point property for the `9`-dimensional Agler model `(ℂ⁹, v₃)` at
`(1, 1, 1)` from Section 11 (`model.tex`) of
Agler--Evans--Lykova--Young, *Boundary behavior of functions in the Schur-Agler class of the
polydisc* (`arXiv:2508.13742v2`).

## Source correspondence

* `\label{ddimensionalexample}` (parts 1--3), `\label{radiallimitddimenional}`:
  `isPolydiscInner_phi3`, `phi3_radial_one`, `tendsto_phi3_radial_one`,
  `phi3_julia_quotient_radial_one`, `phi3ApproachPath`, `tendsto_phi3ApproachPath_one`,
  `phi3_phi3ApproachPath_eq`, `tendsto_phi3_phi3ApproachPath`,
  `not_continuousExtension_phi3_at_one`, `not_subsingleton_clusterSetOn_phi3_one`.
* `model.tex:2`: `exists_distinct_nontangential_limits_phi3ModelVec`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology ContinuousLinearMap OperatorDilation

namespace Papers.arxiv_2508_13742

private lemma differentiable_phi3Den :
    Differentiable ℂ (fun z : Fin 3 → ℂ ↦ MvPolynomial.eval z phi3DenPoly) := by
  simp_rw [eval_phi3DenPoly]; fun_prop

private lemma differentiable_phi3Num :
    Differentiable ℂ (fun z : Fin 3 → ℂ ↦ MvPolynomial.eval z phi3NumPoly) := by
  simp_rw [eval_phi3NumPoly]; fun_prop

/-! ### Section 3: Example 10.2 (1)--(3) and Failure of the `C`-Point Property for `(ℂ⁹, v₃)` -/

private lemma ae_torusMeasure_coord_ne_one : ∀ᵐ ζ ∂torusMeasure 3, ζ 0 ≠ 1 := by
  have hcount : Set.Countable {t : ℝ | circleMap 0 1 t = 1} :=
    (Set.countable_range fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi)).mono fun t ht ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (by simpa [circleMap_zero] using ht)
      have him := congrArg Complex.im hk
      simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero,
        zero_mul, sub_zero, intCast_re, intCast_im, re_ofNat, im_ofNat] at him
      exact ⟨k, by linarith⟩
  rw [ae_iff, torusMeasure_def]
  have hS : MeasurableSet {ζ : Fin 3 → ℂ | ζ 0 = 1} :=
    (isClosed_eq (continuous_apply 0) continuous_const).measurableSet
  change (Measure.map (torusMap 0 1)
      (volume.restrict (Set.Icc (0 : Fin 3 → ℝ) (fun _ ↦ 2 * Real.pi))))
      {ζ : Fin 3 → ℂ | ¬ζ 0 ≠ 1} = 0
  simp only [not_not]
  rw [Measure.map_apply (TauCeti.continuous_torusMap 0 1).measurable hS,
    Measure.restrict_apply (hS.preimage (TauCeti.continuous_torusMap 0 1).measurable)]
  let s : Fin 3 → Set ℝ := fun i ↦
    if i = 0 then {t : ℝ | circleMap 0 1 t = 1} ∩ Set.Icc 0 (2 * Real.pi)
    else Set.Icc 0 (2 * Real.pi)
  have hset : torusMap 0 1 ⁻¹' {ζ : Fin 3 → ℂ | ζ 0 = 1} ∩
      Set.Icc (0 : Fin 3 → ℝ) (fun _ ↦ 2 * Real.pi) = Set.univ.pi s := by
    ext θ; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Icc, mem_univ_pi, Pi.le_def,
      Pi.zero_apply, s]
    refine ⟨fun ⟨hθ0, h0, h2π⟩ i ↦ ?_, fun h ↦ ?_⟩
    · split_ifs with hi
      · subst hi; exact ⟨hθ0, h0 0, h2π 0⟩
      · exact ⟨h0 i, h2π i⟩
    · have h0 := h 0; simp only [↓reduceIte] at h0
      exact ⟨h0.1, fun i ↦ by have hi := h i; split_ifs at hi; exacts [hi.2.1, hi.1],
        fun i ↦ by have hi := h i; split_ifs at hi; exacts [hi.2.2, hi.2]⟩
  rw [hset, MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
  simpa only [s, ↓reduceIte] using measure_mono_null Set.inter_subset_left (hcount.measure_zero _)

private lemma phi3Den_ne_zero_of_mem_torus {ζ : Fin 3 → ℂ} (hζ : ζ ∈ distinguishedTorus 3)
    (hne : ζ 0 ≠ 1) : MvPolynomial.eval ζ phi3DenPoly ≠ 0 := by
  rw [eval_phi3DenPoly]; intro h0
  have hre := congrArg Complex.re h0; simp only [sub_re, re_ofNat, zero_re] at hre
  have hnorm0 : ‖ζ 0‖ = 1 := mem_distinguishedTorus.mp hζ 0
  have h1 : (ζ 1).re ≤ 1 := (Complex.re_le_norm (ζ 1)).trans_eq (mem_distinguishedTorus.mp hζ 1)
  have h2 : (ζ 2).re ≤ 1 := (Complex.re_le_norm (ζ 2)).trans_eq (mem_distinguishedTorus.mp hζ 2)
  have hre0 : (ζ 0).re = 1 := le_antisymm ((Complex.re_le_norm (ζ 0)).trans_eq hnorm0) (by linarith)
  have hnsq := Complex.normSq_eq_norm_sq (ζ 0)
  rw [hnorm0, one_pow, Complex.normSq_apply] at hnsq
  have him0 : (ζ 0).im = 0 := by nlinarith [hre0, hnsq]
  exact hne (Complex.ext (by simpa using hre0) (by simpa using him0))

/-- **Example 10.2 (1) (`\label{ddimensionalexample}`, `example.tex:28, 38-39`)**: `phi3` is an
inner function on `polydisc 3` (`IsPolydiscInner phi3`). -/
theorem isPolydiscInner_phi3 : IsPolydiscInner phi3 := by
  refine ⟨phi3AglerDecomp.isSchurOn, ?_⟩
  filter_upwards [ae_mem_distinguishedTorus 3, ae_torusMeasure_coord_ne_one] with ζ hζ hne
  have hq_ne : MvPolynomial.eval ζ phi3DenPoly ≠ 0 := phi3Den_ne_zero_of_mem_torus hζ hne
  have hnorm_eq : ‖MvPolynomial.eval ζ phi3NumPoly‖ = ‖MvPolynomial.eval ζ phi3DenPoly‖ := by
    have hsos := knese_sum_of_squares ζ
    rw [mem_distinguishedTorus.mp hζ 0, mem_distinguishedTorus.mp hζ 1,
      mem_distinguishedTorus.mp hζ 2] at hsos
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  refine ⟨phi3 ζ, by rw [phi3_def, norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hq_ne)], ?_⟩
  have hpath : Continuous (fun r : ℝ ↦ (r : ℂ) • ζ) :=
    Complex.continuous_ofReal.smul continuous_const
  have h1 : ((1 : ℝ) : ℂ) • ζ = ζ := by simp
  have hdiv : ContinuousAt (fun r : ℝ ↦ phi3 ((r : ℂ) • ζ)) 1 :=
    ((differentiable_phi3Num.continuous.comp hpath).continuousAt.div
      (differentiable_phi3Den.continuous.comp hpath).continuousAt
      (by simpa [h1] using hq_ne)).congr (Eventually.of_forall fun r ↦ (phi3_def _).symm)
  simpa only [h1] using hdiv.tendsto.mono_left nhdsWithin_le_nhds

/-- **Example 10.2 (2) radial evaluation (`example.tex:41-43`)**: for `r ≠ 1`,
`phi3 ((r : ℂ) • 1) = -(r : ℂ) ^ 2`. -/
theorem phi3_radial_one {r : ℝ} (hr : r ≠ 1) :
    phi3 ((r : ℂ) • (1 : Fin 3 → ℂ)) = -(r : ℂ) ^ 2 := by
  have hden : (3 : ℂ) - (r : ℂ) - (r : ℂ) - (r : ℂ) ≠ 0 := fun h ↦ hr <|
    Complex.ofReal_injective
      (sub_eq_zero.mp (show (1 : ℂ) - (r : ℂ) = 0 by linear_combination h / 3)).symm
  rw [phi3_eq]; simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  field_simp [hden]; ring

/-- **Example 10.2 (2) radial limit (`\label{radiallimitddimenional}`, `example.tex:54-56`)**:
`phi3 ((r : ℂ) • 1) → -1` as `r → 1⁻`. -/
theorem tendsto_phi3_radial_one :
    Tendsto (fun r : ℝ ↦ phi3 ((r : ℂ) • (1 : Fin 3 → ℂ))) (𝓝[<] 1) (𝓝 (-1 : ℂ)) := by
  have ht : Tendsto (fun r : ℝ ↦ -(r : ℂ) ^ 2) (𝓝[<] 1) (𝓝 (-1 : ℂ)) := by
    have hc : Continuous (fun r : ℝ ↦ -(r : ℂ) ^ 2) := by fun_prop
    simpa only [Complex.ofReal_one, one_pow] using
      (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' (Eventually.mono self_mem_nhdsWithin fun r hr ↦
    (phi3_radial_one (ne_of_lt hr)).symm)

/-- **Example 10.2 (2) Julia quotient along the radial ray (`example.tex:45-52`)**: for
`r ∈ [0, 1)`, `(r : ℂ) • 1 ∈ polydisc 3` and the Julia quotient equals `1 + r ≤ 2`. -/
theorem phi3_julia_quotient_radial_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (r : ℂ) • (1 : Fin 3 → ℂ) ∈ polydisc 3 ∧
      (1 - ‖phi3 ((r : ℂ) • (1 : Fin 3 → ℂ))‖) /
        (1 - ‖(r : ℂ) • (1 : Fin 3 → ℂ)‖) = 1 + r ∧ 1 + r ≤ 2 := by
  have hmem : (r : ℂ) • (1 : Fin 3 → ℂ) ∈ polydisc 3 := mem_polydisc.mpr fun j ↦ by
    simp [Real.norm_of_nonneg hr0, hr1]
  have hnorm1 : ‖(1 : Fin 3 → ℂ)‖ = 1 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
      (by simpa only [Pi.one_apply, norm_one] using norm_le_pi_norm (1 : Fin 3 → ℂ) 0)
  have hnorm_z : ‖(r : ℂ) • (1 : Fin 3 → ℂ)‖ = r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0, hnorm1, mul_one]
  have hnorm_phi : ‖phi3 ((r : ℂ) • (1 : Fin 3 → ℂ))‖ = r ^ 2 := by
    rw [phi3_radial_one hr1.ne, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  refine ⟨hmem, ?_, by linarith⟩
  rw [hnorm_phi, hnorm_z]; field_simp [show (1 - r : ℝ) ≠ 0 by linarith]; ring

private def costaraSymPath (t : ℝ) : ℂ × ℂ × ℂ :=
  (((1 - t : ℝ) * (3 - 2 * t) : ℝ),
    ((1 - t : ℝ) * (1 + (1 - t) * (2 - t)) : ℝ), ((1 - t : ℝ) : ℂ))

private lemma costaraSymPath_mem_symmetrizedTridisc {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    costaraSymPath t ∈ symmetrizedTridisc := by
  have h1t_ball : ((1 - t : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hz_mem :
      ((((1 - t) * (2 - t) : ℝ) : ℂ), ((1 - t : ℝ) : ℂ)) ∈ Complex.symmetrizedBidisc :=
    mem_symmetrizedBidisc_of_eq h1t_ball h1t_ball
      (by rw [RCLike.star_def, Complex.conj_ofReal]; push_cast; ring)
  refine mem_symmetrizedTridisc_of_eq h1t_ball hz_mem ?_ ?_ <;>
    (dsimp [costaraSymPath]; rw [Complex.conj_ofReal]; push_cast; ring)

private def sortThreeRootsByDistOne (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let ab := if ‖1 - u 0‖ ≤ ‖1 - u 1‖ then (u 0, u 1) else (u 1, u 0)
  if ‖1 - ab.2‖ ≤ ‖1 - u 2‖ then ![ab.1, ab.2, u 2]
  else if ‖1 - ab.1‖ ≤ ‖1 - u 2‖ then ![ab.1, u 2, ab.2]
  else ![u 2, ab.1, ab.2]

private lemma sortThreeRootsByDistOne_spec (u : Fin 3 → ℂ) :
    let v := sortThreeRootsByDistOne u
    (∀ z : ℂ, (z - v 0) * (z - v 1) * (z - v 2) = (z - u 0) * (z - u 1) * (z - u 2)) ∧
    (u ∈ polydisc 3 → v ∈ polydisc 3) ∧
    ‖1 - v 0‖ ≤ ‖1 - v 1‖ ∧ ‖1 - v 1‖ ≤ ‖1 - v 2‖ := by
  have hmem {i j k : Fin 3} (hu : u ∈ polydisc 3) : ![u i, u j, u k] ∈ polydisc 3 :=
    mem_polydisc.mpr fun m ↦ by fin_cases m <;> exact mem_polydisc.mp hu _
  dsimp only [sortThreeRootsByDistOne]
  by_cases hab : ‖1 - u 0‖ ≤ ‖1 - u 1‖ <;> simp only [hab, ↓reduceIte]
  · by_cases hbc : ‖1 - u 1‖ ≤ ‖1 - u 2‖ <;> simp only [hbc, ↓reduceIte]
    · exact ⟨fun _ ↦ by simp, hmem, hab, hbc⟩
    · by_cases hac : ‖1 - u 0‖ ≤ ‖1 - u 2‖ <;> simp only [hac, ↓reduceIte]
      · exact ⟨fun _ ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring, hmem, hac, le_of_not_ge hbc⟩
      · exact ⟨fun _ ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring, hmem, le_of_not_ge hac, hab⟩
  · have hba : ‖1 - u 1‖ ≤ ‖1 - u 0‖ := le_of_not_ge hab
    by_cases hac : ‖1 - u 0‖ ≤ ‖1 - u 2‖ <;> simp only [hac, ↓reduceIte]
    · exact ⟨fun _ ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring, hmem, hba, hac⟩
    · by_cases hbc : ‖1 - u 1‖ ≤ ‖1 - u 2‖ <;> simp only [hbc, ↓reduceIte]
      · exact ⟨fun _ ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring, hmem, hbc, le_of_not_ge hac⟩
      · exact ⟨fun _ ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring, hmem, le_of_not_ge hbc, hba⟩

/-- Lifted Costara path `λ : ℝ → Fin 3 → ℂ` in `polydisc 3` for `t ∈ (0, 1)`, ordered so that
`‖1 - λ₀(t)‖ ≤ ‖1 - λ₁(t)‖ ≤ ‖1 - λ₂(t)‖` (`\label{numberedinequality}`, `example.tex:89-98`). -/
def phi3ApproachPath (t : ℝ) : Fin 3 → ℂ :=
  if ht : 0 < t ∧ t < 1 then
    sortThreeRootsByDistOne
      (mem_symmetrizedTridisc.mp (costaraSymPath_mem_symmetrizedTridisc ht.1 ht.2)).choose
  else 0

private lemma phi3ApproachPath_props {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let v := phi3ApproachPath t
    let s := costaraSymPath t
    v ∈ polydisc 3 ∧
      elemSym1 v = s.1 ∧ elemSym2 v = s.2.1 ∧ elemSym3 v = s.2.2 ∧
      ‖1 - v 0‖ ≤ ‖1 - v 1‖ ∧ ‖1 - v 1‖ ≤ ‖1 - v 2‖ ∧
      ∀ z : ℂ, (z - v 0) * (z - v 1) * (z - v 2) = z ^ 3 - s.1 * z ^ 2 + s.2.1 * z - s.2.2 := by
  let u := (mem_symmetrizedTridisc.mp (costaraSymPath_mem_symmetrizedTridisc ht0 ht1)).choose
  have hu_spec :=
    (mem_symmetrizedTridisc.mp (costaraSymPath_mem_symmetrizedTridisc ht0 ht1)).choose_spec
  have hsort := sortThreeRootsByDistOne_spec u
  have hv_eq : phi3ApproachPath t = sortThreeRootsByDistOne u := by
    rw [phi3ApproachPath, dite_eq_left_of_eq_true (eq_true ⟨ht0, ht1⟩)]
  rcases hu_spec with ⟨hu_mem, hs_eq⟩
  have hs1 : (costaraSymPath t).1 = elemSym1 u := congrArg Prod.fst hs_eq
  have hs2 : (costaraSymPath t).2.1 = elemSym2 u := congrArg (Prod.fst ∘ Prod.snd) hs_eq
  have hs3 : (costaraSymPath t).2.2 = elemSym3 u := congrArg (Prod.snd ∘ Prod.snd) hs_eq
  have hcubic_v : ∀ z : ℂ,
      (z - phi3ApproachPath t 0) * (z - phi3ApproachPath t 1) * (z - phi3ApproachPath t 2) =
      z ^ 3 - (costaraSymPath t).1 * z ^ 2 + (costaraSymPath t).2.1 * z -
        (costaraSymPath t).2.2 := fun z ↦ by
    rw [hv_eq, hsort.1 z, hs1, hs2, hs3, elemSym1_def, elemSym2_def, elemSym3_def]; ring
  have h0 := hcubic_v 0; have h1 := hcubic_v 1; have hm1 := hcubic_v (-1)
  refine ⟨hv_eq ▸ hsort.2.1 hu_mem,
    by rw [elemSym1_def]; linear_combination (norm := ring) h0 - (h1 + hm1) / 2,
    by rw [elemSym2_def]; linear_combination (norm := ring) (h1 - hm1) / 2,
    by rw [elemSym3_def]; linear_combination -h0,
    by simpa [hv_eq] using hsort.2.2.1, by simpa [hv_eq] using hsort.2.2.2, hcubic_v⟩

/-- For every `t ∈ (0, 1)`, `phi3ApproachPath t ∈ polydisc 3`. -/
theorem phi3ApproachPath_mem_polydisc {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    phi3ApproachPath t ∈ polydisc 3 := (phi3ApproachPath_props ht0 ht1).1

private lemma tendsto_nhdsGT_zero_of_continuous {α : Type*} [TopologicalSpace α]
    {f : ℝ → α} (hf : Continuous f) : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
  hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_zero_of_pow_tendsto_zero {f : ℝ → ℝ} {n : ℕ}
    (hnn : ∀ᶠ t in 𝓝[>] 0, 0 ≤ f t) (hpow : Tendsto (fun t ↦ f t ^ n) (𝓝[>] 0) (𝓝 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hpow ⊢; intro ε hε
  filter_upwards [hnn, hpow (ε ^ n) (pow_pos hε n)] with t ht0 hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg ht0 n)] at hlt
  exact lt_of_not_ge fun hge ↦ not_lt_of_ge (pow_le_pow_left₀ hε.le hge n) hlt

/-- **Example 10.2 (3) path convergence (`example.tex:99-126`)**: `phi3ApproachPath t → 1` as
`t → 0⁺`. -/
theorem tendsto_phi3ApproachPath_one :
    Tendsto phi3ApproachPath (𝓝[>] (0 : ℝ)) (𝓝 (1 : Fin 3 → ℂ)) := by
  let s₁ : ℝ → ℂ := fun t ↦ (costaraSymPath t).1
  let s₂ : ℝ → ℂ := fun t ↦ (costaraSymPath t).2.1
  let s₃ : ℝ → ℂ := fun t ↦ (costaraSymPath t).2.2
  have hs₁_lim : Tendsto s₁ (𝓝[>] 0) (𝓝 3) := (by dsimp [s₁, costaraSymPath]; norm_num :
    s₁ 0 = 3) ▸ tendsto_nhdsGT_zero_of_continuous (by unfold s₁ costaraSymPath; dsimp; fun_prop)
  have hs₂_lim : Tendsto s₂ (𝓝[>] 0) (𝓝 3) := (by dsimp [s₂, costaraSymPath]; norm_num :
    s₂ 0 = 3) ▸ tendsto_nhdsGT_zero_of_continuous (by unfold s₂ costaraSymPath; dsimp; fun_prop)
  have hs₃_lim : Tendsto s₃ (𝓝[>] 0) (𝓝 1) := (by dsimp [s₃, costaraSymPath]; norm_num :
    s₃ 0 = 1) ▸ tendsto_nhdsGT_zero_of_continuous (by unfold s₃ costaraSymPath; dsimp; fun_prop)
  have hP1_lim : Tendsto (fun t ↦ ‖(1 : ℂ) - s₁ t + s₂ t - s₃ t‖) (𝓝[>] 0) (𝓝 0) := by
    have hc := ((tendsto_const_nhds (x := (1 : ℂ)).sub hs₁_lim).add hs₂_lim).sub hs₃_lim
    rw [show (1 : ℂ) - 3 + 3 - 1 = 0 by ring] at hc; simpa using hc.norm
  have hv0_lim : Tendsto (fun t ↦ phi3ApproachPath t 0) (𝓝[>] 0) (𝓝 1) := by
    have hv0_cube : Tendsto (fun t ↦ ‖1 - phi3ApproachPath t 0‖ ^ 3) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP1_lim
        (Eventually.of_forall fun _ ↦ by positivity)
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
            obtain ⟨_, _, _, _, h01, h12, hcub⟩ := phi3ApproachPath_props ht.1 ht.2
            have hc1 := congrArg norm (hcub 1); simp only [norm_mul, one_pow] at hc1
            calc ‖1 - phi3ApproachPath t 0‖ ^ 3
                = ‖1 - phi3ApproachPath t 0‖ * ‖1 - phi3ApproachPath t 0‖ *
                    ‖1 - phi3ApproachPath t 0‖ := by ring
              _ ≤ ‖1 - phi3ApproachPath t 0‖ * ‖1 - phi3ApproachPath t 1‖ *
                    ‖1 - phi3ApproachPath t 2‖ :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h01 (norm_nonneg _))
                    (h01.trans h12) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              _ = ‖(1 : ℂ) - s₁ t + s₂ t - s₃ t‖ := by simpa [s₁, s₂, s₃] using hc1)
    simpa using tendsto_const_nhds (x := (1 : ℂ)).sub <|
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_zero_of_pow_tendsto_zero (Eventually.of_forall fun _ ↦ norm_nonneg _) hv0_cube
  let b₁ : ℝ → ℂ := fun t ↦ s₁ t - phi3ApproachPath t 0
  let b₀ : ℝ → ℂ := fun t ↦ phi3ApproachPath t 0 ^ 2 - s₁ t * phi3ApproachPath t 0 + s₂ t
  have hqt1_lim : Tendsto (fun t ↦ ‖(1 : ℂ) - b₁ t + b₀ t‖) (𝓝[>] 0) (𝓝 0) := by
    have hb₁ : Tendsto b₁ (𝓝[>] 0) (𝓝 2) := by
      simpa [show (3 : ℂ) - 1 = 2 by ring] using hs₁_lim.sub hv0_lim
    have hb₀ : Tendsto b₀ (𝓝[>] 0) (𝓝 1) := by
      simpa [show (1 : ℂ) ^ 2 - 3 * 1 + 3 = 1 by ring] using
        ((hv0_lim.pow 2).sub (hs₁_lim.mul hv0_lim)).add hs₂_lim
    have h := (tendsto_const_nhds (x := (1 : ℂ)).sub hb₁).add hb₀
    rw [show (1 : ℂ) - 2 + 1 = 0 by ring] at h; simpa using h.norm
  have hv1_lim : Tendsto (fun t ↦ phi3ApproachPath t 1) (𝓝[>] 0) (𝓝 1) := by
    have hv1_sq : Tendsto (fun t ↦ ‖1 - phi3ApproachPath t 1‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hqt1_lim
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
            obtain ⟨_, he1, he2, _, _, h12, _⟩ := phi3ApproachPath_props ht.1 ht.2
            have hq_id : (1 - phi3ApproachPath t 1) * (1 - phi3ApproachPath t 2) =
                1 - b₁ t + b₀ t := by
              dsimp only [b₁, b₀, s₁, s₂]; rw [← he1, ← he2, elemSym1_def, elemSym2_def]; ring
            rw [sq, ← hq_id, norm_mul]
            exact mul_le_mul_of_nonneg_left h12 (norm_nonneg _))
    simpa using tendsto_const_nhds (x := (1 : ℂ)).sub <|
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_zero_of_pow_tendsto_zero (Eventually.of_forall fun _ ↦ norm_nonneg _) hv1_sq
  have hv2_lim : Tendsto (fun t ↦ phi3ApproachPath t 2) (𝓝[>] 0) (𝓝 1) := by
    have hsum : Tendsto (fun t ↦ s₁ t - phi3ApproachPath t 0 - phi3ApproachPath t 1)
        (𝓝[>] 0) (𝓝 1) := by
      simpa [show (3 : ℂ) - 1 - 1 = 1 by ring] using (hs₁_lim.sub hv0_lim).sub hv1_lim
    refine hsum.congr' (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
    obtain ⟨_, he1, _, _, _, _, _⟩ := phi3ApproachPath_props ht.1 ht.2
    dsimp only [s₁]; rw [← he1, elemSym1_def]; ring
  exact tendsto_pi_nhds.mpr fun j ↦ by fin_cases j <;> assumption

/-- **Example 10.2 (3) evaluation along `phi3ApproachPath` (`example.tex:128-132`)**: for
`t ∈ (0, 1)`, `phi3 (phi3ApproachPath t) = ((1 - t) * (3 - t)) / (5 - 2 * t)`. -/
theorem phi3_phi3ApproachPath_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    phi3 (phi3ApproachPath t) = (((1 - t) * (3 - t) : ℂ) / (5 - 2 * t)) := by
  obtain ⟨_, he1, he2, he3, _, _, _⟩ := phi3ApproachPath_props ht0 ht1
  rw [phi3_eq_elemSym, he1, he2, he3]; dsimp only [costaraSymPath]
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hden : (3 : ℂ) - (((1 - t) * (3 - 2 * t) : ℝ) : ℂ) = (t : ℂ) * (5 - 2 * t) := by
    push_cast; ring
  have hnum : (3 : ℂ) * ((1 - t : ℝ) : ℂ) - (((1 - t) * (1 + (1 - t) * (2 - t)) : ℝ) : ℂ) =
      (t : ℂ) * ((1 - t) * (3 - t)) := by push_cast; ring
  rw [hden, hnum, mul_div_mul_left _ _ ht_ne]

/-- **Example 10.2 (3) limit `3 / 5` along `phi3ApproachPath` (`example.tex:132-133`)**:
`phi3 (phi3ApproachPath t) → 3 / 5` as `t → 0⁺`. -/
theorem tendsto_phi3_phi3ApproachPath :
    Tendsto (fun t : ℝ ↦ phi3 (phi3ApproachPath t)) (𝓝[>] 0) (𝓝 (3 / 5 : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ (((1 - t) * (3 - t) : ℂ) / (5 - 2 * t))
  have hg_cont : ContinuousAt g 0 :=
    (by fun_prop : Continuous fun t : ℝ ↦ ((1 - t : ℂ) * (3 - t))).continuousAt.div
      (by fun_prop : Continuous fun t : ℝ ↦ (5 - 2 * (t : ℂ))).continuousAt (by norm_num)
  have h0 : g 0 = (3 / 5 : ℂ) := by dsimp [g]; norm_num
  refine ((h0 ▸ hg_cont.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact (phi3_phi3ApproachPath_eq ht.1 ht.2).symm

private lemma tendsto_radial_polydisc :
    Tendsto (fun r : ℝ ↦ (r : ℂ) • (1 : Fin 3 → ℂ)) (𝓝[<] 1) (𝓝[polydisc 3] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous (fun r : ℝ ↦ (r : ℂ) • (1 : Fin 3 → ℂ)) :=
      Complex.continuous_ofReal.smul continuous_const
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact (phi3_julia_quotient_radial_one hr.1 hr.2).1

private lemma tendsto_approachPath_polydisc :
    Tendsto phi3ApproachPath (𝓝[>] 0) (𝓝[polydisc 3] 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_phi3ApproachPath_one <| by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact phi3ApproachPath_mem_polydisc ht.1 ht.2

/-- **Example 10.2 (3) no continuous extension at `(1, 1, 1)` (`example.tex:58-62, 134`)**:
`phi3` admits no extension `ψ` agreeing with `phi3` on `polydisc 3` that is continuous on
`polydisc 3 ∪ {1}` at `1`. -/
theorem not_continuousExtension_phi3_at_one :
    ¬ ∃ ψ : (Fin 3 → ℂ) → ℂ, EqOn ψ phi3 (polydisc 3) ∧
      ContinuousWithinAt ψ (polydisc 3 ∪ {1}) 1 := by
  rintro ⟨ψ, hψ_eq, hψ_cont⟩
  have hsub : 𝓝[polydisc 3] (1 : Fin 3 → ℂ) ≤ 𝓝[polydisc 3 ∪ {1}] 1 :=
    nhdsWithin_mono 1 subset_union_left
  have hψ1_rad : Tendsto (fun r : ℝ ↦ phi3 ((r : ℂ) • (1 : Fin 3 → ℂ))) (𝓝[<] 1) (𝓝 (ψ 1)) := by
    refine ((hψ_cont.tendsto.mono_left hsub).comp tendsto_radial_polydisc).congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact hψ_eq (phi3_julia_quotient_radial_one hr.1 hr.2).1
  have hψ1_path : Tendsto (fun t : ℝ ↦ phi3 (phi3ApproachPath t)) (𝓝[>] 0) (𝓝 (ψ 1)) := by
    refine ((hψ_cont.tendsto.mono_left hsub).comp tendsto_approachPath_polydisc).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hψ_eq (phi3ApproachPath_mem_polydisc ht.1 ht.2)
  have h1 := tendsto_nhds_unique hψ1_rad tendsto_phi3_radial_one
  have h2 := tendsto_nhds_unique hψ1_path tendsto_phi3_phi3ApproachPath
  norm_num [h1] at h2

/-- **Example 10.2 (3) cluster set at `(1, 1, 1)` (`example.tex:30-31, 134-135`)**: both `-1` and
`3 / 5` belong to `TauCeti.clusterSetOn phi3 (polydisc 3) 1`, so the cluster set of `phi3` on
`polydisc 3` at `1` is not a subsingleton. -/
theorem not_subsingleton_clusterSetOn_phi3_one :
    (-1 : ℂ) ∈ TauCeti.clusterSetOn phi3 (polydisc 3) 1 ∧
    (3 / 5 : ℂ) ∈ TauCeti.clusterSetOn phi3 (polydisc 3) 1 ∧
    ¬ (TauCeti.clusterSetOn phi3 (polydisc 3) 1).Subsingleton := by
  have hm1 : (-1 : ℂ) ∈ TauCeti.clusterSetOn phi3 (polydisc 3) 1 := by
    have hcomp : MapClusterPt (-1 : ℂ) (𝓝[<] (1 : ℝ))
        (phi3 ∘ fun r : ℝ ↦ (r : ℂ) • (1 : Fin 3 → ℂ)) := tendsto_phi3_radial_one.mapClusterPt
    rw [mapClusterPt_comp] at hcomp
    exact TauCeti.mem_clusterSetOn_iff.mpr (hcomp.mono tendsto_radial_polydisc)
  have h35 : (3 / 5 : ℂ) ∈ TauCeti.clusterSetOn phi3 (polydisc 3) 1 := by
    have hcomp : MapClusterPt (3 / 5 : ℂ) (𝓝[>] (0 : ℝ)) (phi3 ∘ phi3ApproachPath) :=
      tendsto_phi3_phi3ApproachPath.mapClusterPt
    rw [mapClusterPt_comp] at hcomp
    exact TauCeti.mem_clusterSetOn_iff.mpr (hcomp.mono tendsto_approachPath_polydisc)
  exact ⟨hm1, h35, fun hsub ↦ by have heq := hsub hm1 h35; norm_num at heq⟩

private lemma kneseW_ray_diag (t : ℝ) :
    kneseW (1 - (t : ℂ)) (1 - (t : ℂ)) =
      (3 * (t : ℂ)) •
        WithLp.toLp 2 ![(-1 + (t : ℂ)) / Real.sqrt 3, (1 : ℂ) / Real.sqrt 3, 0] := by
  have hs3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
  fin_cases k
  · change kneseW _ _ 0 = (3 * (t : ℂ)) * ((-1 + (t : ℂ)) / Real.sqrt 3)
    rw [kneseW_apply_zero, kneseS1_eq]; field_simp [hs3_ne]; ring_nf; simp only [hs3_sq]; ring
  · change kneseW _ _ 1 = (3 * (t : ℂ)) * ((1 : ℂ) / Real.sqrt 3)
    rw [kneseW_apply_one, kneseS2_eq]; field_simp [hs3_ne]; ring_nf; simp only [hs3_sq]; ring
  · change kneseW _ _ 2 = (3 * (t : ℂ)) * 0; rw [kneseW_apply_two, kneseS3_eq]; ring

private lemma kneseW_ray_off (t : ℝ) :
    kneseW (1 - 2 * (t : ℂ)) (1 - 2 * (t : ℂ)) =
      (5 * (t : ℂ)) •
        WithLp.toLp 2 ![(Real.sqrt 3 : ℂ) * (-2 + 4 * t) / 5, 2 * Real.sqrt 3 / 5, 0] ∧
    kneseW (1 - (t : ℂ)) (1 - 2 * (t : ℂ)) =
      (5 * (t : ℂ)) •
        WithLp.toLp 2 ![(Real.sqrt 3 : ℂ) * (-3 / 2 + 2 * t) / 5, 3 * Real.sqrt 3 / 10,
          1 / (5 * Real.sqrt 2)] := by
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  refine ⟨WithLp.ofLp_injective 2 (funext fun k ↦ ?_),
      WithLp.ofLp_injective 2 (funext fun k ↦ ?_)⟩ <;> fin_cases k
  · change kneseW _ _ 0 = (5 * (t : ℂ)) * ((Real.sqrt 3 : ℂ) * (-2 + 4 * t) / 5)
    rw [kneseW_apply_zero, kneseS1_eq]; ring
  · change kneseW _ _ 1 = (5 * (t : ℂ)) * (2 * Real.sqrt 3 / 5)
    rw [kneseW_apply_one, kneseS2_eq]; ring
  · change kneseW _ _ 2 = (5 * (t : ℂ)) * 0; rw [kneseW_apply_two, kneseS3_eq]; ring
  · change kneseW _ _ 0 = (5 * (t : ℂ)) * ((Real.sqrt 3 : ℂ) * (-3 / 2 + 2 * t) / 5)
    rw [kneseW_apply_zero, kneseS1_eq]; ring
  · change kneseW _ _ 1 = (5 * (t : ℂ)) * (3 * Real.sqrt 3 / 10)
    rw [kneseW_apply_one, kneseS2_eq]; ring
  · change kneseW _ _ 2 = (5 * (t : ℂ)) * (1 / (5 * Real.sqrt 2))
    rw [kneseW_apply_two, kneseS3_eq]; field_simp [hs2_ne]; ring

private lemma continuous_toLp3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b c : ℝ → E) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![a t, b t, c t] : PiLp 2 fun _ : Fin 3 ↦ E)) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ E)).symm.continuous.comp <|
    continuous_pi fun j ↦ by fin_cases j <;> assumption

private lemma norm_sub_one_ofReal {s : ℝ} (hs : 0 ≤ s) : ‖((1 - s : ℝ) : ℂ) - 1‖ = s := by
  rw [show ((1 - s : ℝ) : ℂ) - 1 = -((s : ℝ) : ℂ) by push_cast; ring, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg hs]

/-- **Failure of the `C`-point property for `phi3AglerDecomp` at `(1, 1, 1)` (`model.tex:2`)**:
there exist two nontangential rays `γ₁, γ₂ : ℝ → Fin 3 → ℂ` on `(0, 1 / 2)` converging to `1` as
`t → 0⁺` along which `phi3ModelVec` converges to distinct vectors `x₁ ≠ x₂` in
`TridiscModelSpace`. -/
theorem exists_distinct_nontangential_limits_phi3ModelVec :
    ∃ (γ₁ γ₂ : ℝ → Fin 3 → ℂ) (x₁ x₂ : TridiscModelSpace),
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), γ₁ t ∈ polydisc 3 ∧ γ₂ t ∈ polydisc 3 ∧
        ‖γ₁ t - 1‖ ≤ 2 * (1 - ‖γ₁ t‖) ∧ ‖γ₂ t - 1‖ ≤ 2 * (1 - ‖γ₂ t‖)) ∧
      Tendsto γ₁ (𝓝[>] 0) (𝓝 1) ∧ Tendsto γ₂ (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (phi3ModelVec ∘ γ₁) (𝓝[>] 0) (𝓝 x₁) ∧
      Tendsto (phi3ModelVec ∘ γ₂) (𝓝[>] 0) (𝓝 x₂) ∧ x₁ ≠ x₂ := by
  let γ₁ : ℝ → Fin 3 → ℂ := fun t _ ↦ ((1 - t : ℝ) : ℂ)
  let γ₂ : ℝ → Fin 3 → ℂ := fun t ↦ ![((1 - t : ℝ) : ℂ), ((1 - 2 * t : ℝ) : ℂ),
    ((1 - 2 * t : ℝ) : ℂ)]
  let u₁ : ℝ → EuclideanSpace ℂ (Fin 3) := fun t ↦
    WithLp.toLp 2 ![(-1 + (t : ℂ)) / Real.sqrt 3, (1 : ℂ) / Real.sqrt 3, 0]
  let u₂₀ : ℝ → EuclideanSpace ℂ (Fin 3) := fun t ↦
    WithLp.toLp 2 ![(Real.sqrt 3 : ℂ) * (-2 + 4 * t) / 5, 2 * Real.sqrt 3 / 5, 0]
  let u₂₁ : ℝ → EuclideanSpace ℂ (Fin 3) := fun t ↦
    WithLp.toLp 2 ![(Real.sqrt 3 : ℂ) * (-3 / 2 + 2 * t) / 5, 3 * Real.sqrt 3 / 10,
      1 / (5 * Real.sqrt 2)]
  let f₁ : ℝ → TridiscModelSpace := fun t ↦ WithLp.toLp 2 ![u₁ t, u₁ t, u₁ t]
  let f₂ : ℝ → TridiscModelSpace := fun t ↦ WithLp.toLp 2 ![u₂₀ t, u₂₁ t, u₂₁ t]
  refine ⟨γ₁, γ₂, f₁ 0, f₂ 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ⟨ht0, ht12⟩
    have hn1 (s : ℝ) (hs : 0 ≤ s) : ‖(s : ℂ)‖ = s := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs]
    have h1 : γ₁ t ∈ polydisc 3 := mem_polydisc.mpr fun _ ↦ by
      dsimp [γ₁]; rw [hn1 _ (by linarith)]; linarith
    have h2 : γ₂ t ∈ polydisc 3 := mem_polydisc.mpr fun j ↦ by
      fin_cases j <;> dsimp [γ₂] <;> rw [hn1 _ (by linarith)] <;> linarith
    have hn1_le : ‖γ₁ t‖ ≤ 1 - t := (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun _ ↦ by
      dsimp [γ₁]; rw [hn1 _ (by linarith)]
    have hn2_le : ‖γ₂ t‖ ≤ 1 - t := (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun j ↦ by
      fin_cases j <;> dsimp [γ₂] <;> rw [hn1 _ (by linarith)] <;> linarith
    have hd1 : ‖γ₁ t - 1‖ ≤ t := (pi_norm_le_iff_of_nonneg ht0.le).mpr fun _ ↦ by
      dsimp [γ₁]; rw [norm_sub_one_ofReal ht0.le]
    have hd2 : ‖γ₂ t - 1‖ ≤ 2 * t := (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun j ↦ by
      fin_cases j <;> dsimp [γ₂] <;> rw [norm_sub_one_ofReal (by linarith)]; linarith
    exact ⟨h1, h2, by linarith, by linarith⟩
  · exact tendsto_pi_nhds.mpr fun _ ↦ by
      simpa [γ₁] using tendsto_nhdsGT_zero_of_continuous
        (by fun_prop : Continuous fun t : ℝ ↦ ((1 - t : ℝ) : ℂ))
  · exact tendsto_pi_nhds.mpr fun j ↦ by
      have hc1 : Continuous fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) := by fun_prop
      have hc2 : Continuous fun t : ℝ ↦ ((1 - 2 * t : ℝ) : ℂ) := by fun_prop
      fin_cases j <;> [simpa [γ₂] using tendsto_nhdsGT_zero_of_continuous hc1;
        simpa [γ₂] using tendsto_nhdsGT_zero_of_continuous hc2;
        simpa [γ₂] using tendsto_nhdsGT_zero_of_continuous hc2]
  · have hu₁ : Continuous u₁ :=
      continuous_toLp3 _ _ _ (by fun_prop) continuous_const continuous_const
    refine (tendsto_nhdsGT_zero_of_continuous (continuous_toLp3 _ _ _ hu₁ hu₁ hu₁)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_ne : 3 * (t : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht.1.ne')
    have hq : MvPolynomial.eval (γ₁ t) phi3DenPoly = 3 * (t : ℂ) := by
      rw [eval_phi3DenPoly]; dsimp only [γ₁]; push_cast; ring
    have hdiag : kneseW (1 - (t : ℂ)) (1 - (t : ℂ)) = (3 * (t : ℂ)) • u₁ t := kneseW_ray_diag t
    have hstep (v : EuclideanSpace ℂ (Fin 3)) (hv : v = kneseW (1 - (t : ℂ)) (1 - (t : ℂ))) :
        u₁ t = (3 * (t : ℂ))⁻¹ • v := by
      rw [hv, hdiag, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
    refine WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
    change f₁ t j = phi3ModelVec (γ₁ t) j; rw [phi3ModelVec_apply, hq]
    fin_cases j <;> refine hstep _ ?_ <;>
      simp [phi3ModelNum_zero, phi3ModelNum_one, phi3ModelNum_two, γ₁]
  · have hu₂₀ : Continuous u₂₀ :=
      continuous_toLp3 _ _ _ (by fun_prop) continuous_const continuous_const
    have hu₂₁ : Continuous u₂₁ :=
      continuous_toLp3 _ _ _ (by fun_prop) continuous_const continuous_const
    refine (tendsto_nhdsGT_zero_of_continuous
      (continuous_toLp3 _ _ _ hu₂₀ hu₂₁ hu₂₁)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_ne : 5 * (t : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht.1.ne')
    have hq : MvPolynomial.eval (γ₂ t) phi3DenPoly = 5 * (t : ℂ) := by
      rw [eval_phi3DenPoly]
      simp only [γ₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    have h1 : kneseW (1 - 2 * (t : ℂ)) (1 - 2 * (t : ℂ)) = (5 * (t : ℂ)) • u₂₀ t :=
      (kneseW_ray_off t).1
    have h2 : kneseW (1 - (t : ℂ)) (1 - 2 * (t : ℂ)) = (5 * (t : ℂ)) • u₂₁ t :=
      (kneseW_ray_off t).2
    have hinv (w : EuclideanSpace ℂ (Fin 3)) {v : EuclideanSpace ℂ (Fin 3)}
        (hv : v = (5 * (t : ℂ)) • w) : w = (5 * (t : ℂ))⁻¹ • v := by
      rw [hv, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
    refine WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
    change f₂ t j = phi3ModelVec (γ₂ t) j; rw [phi3ModelVec_apply, hq]
    fin_cases j
    · exact hinv _ (by simpa [phi3ModelNum_zero, γ₂, f₂] using h1)
    · exact hinv _ (by simpa [phi3ModelNum_one, γ₂, f₂] using h2)
    · exact hinv _ (by simpa [phi3ModelNum_two, γ₂, f₂] using h2)
  · intro heq
    have hcoord : (0 : ℂ) = (1 / (5 * Real.sqrt 2) : ℂ) := by
      change f₁ 0 1 2 = f₂ 0 1 2; rw [heq]
    exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))) hcoord.symm

end Papers.arxiv_2508_13742
