module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Kołaczek, Vladimir Müller, "Real
   linear operators and numerical ranges", arXiv:2508.04347 (v1),
   https://arxiv.org/abs/2508.04347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Papers.arxiv_2508_04347.Basic
import PaperLib.Analysis.NormedSpace.KadetsRenorming
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite-Dimensional Complex Smooth Renorming and Duality-Map Helpers

This module provides finite-dimensional complex renorming, approximate duality maps, unit-sphere
paths, and finite-dimensional subspace closures supporting the Section 5 numerical-range theorems
in Damian Kołaczek and Vladimir Müller, *Real linear operators and numerical ranges*
(`arXiv:2508.04347v1`).

## Main declarations

* `Papers.«arxiv-2508.04347».continuous_dualityMap_of_finiteDimensional`: norm-to-norm continuity
  of the duality map on a finite-dimensional smooth complex normed space.
* `Papers.«arxiv-2508.04347».exists_finiteDim_smooth_embedding`: `(1 + δ)`-isomorphic embedding of
  any finite-dimensional complex normed space into a finite-dimensional smooth complex Banach space.
* `Papers.«arxiv-2508.04347».exists_smooth_complex_dualityMap`: continuous conjugate-homogeneous
  approximate duality map `J : E → StrongDual ℂ E` on any finite-dimensional complex normed space.
* `Papers.«arxiv-2508.04347».exists_unitSphere_path`,
  `Papers.«arxiv-2508.04347».exists_finDim_rank_ge_two`,
  `Papers.«arxiv-2508.04347».exists_finDim_rank_ge_two_containing`,
  `Papers.«arxiv-2508.04347».exists_finDim_image_sup`,
  `Papers.«arxiv-2508.04347».exists_finDim_antilinear_image_sup`: unit-sphere path connectedness
  and finite-dimensional invariant-closure helpers.
-/

public section

namespace Papers.arxiv_2508_04347

open Filter Function Metric Set Topology
open scoped ComplexConjugate Interval Real

/-! ### Finite-dimensional complex smooth renorming and continuity of duality maps -/

section FiniteDimSmoothRenorming

private lemma seminorm_continuous_of_bound {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (N : Seminorm ℝ V) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x : V, N x ≤ C * ‖x‖) :
    Continuous N := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  refine ⟨ε / (C + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : N y - N x ≤ N (y - x) := by
    have htri := map_add_le_add N (y - x) x
    rw [sub_add_cancel, add_comm] at htri
    linarith
  have h2 : N x - N y ≤ N (x - y) := by
    have htri := map_add_le_add N (x - y) y
    rw [sub_add_cancel, add_comm] at htri
    linarith
  have h3 : N (y - x) ≤ C * dist y x := by rw [dist_eq_norm]; exact hb (y - x)
  have h4 : N (x - y) ≤ C * dist y x := by rw [dist_comm, dist_eq_norm]; exact hb (x - y)
  have h5 : C * dist y x < ε := by
    have hmul : (C + 1) * dist y x < ε := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hy
    nlinarith [dist_nonneg (x := y) (y := x)]
  exact ⟨by linarith, by linarith⟩

/-- On a finite-dimensional smooth complex normed space, the duality map is norm-continuous. -/
public lemma continuous_dualityMap_of_finiteDimensional
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedSpace.IsSmoothNorm F] :
    Continuous (NormedSpace.dualityMap ℂ : F → StrongDual ℂ F) := by
  have : FiniteDimensional ℂ (StrongDual ℂ F) := Module.Finite.of_injective
    (ContinuousLinearMap.coeLM ℂ : StrongDual ℂ F →ₗ[ℂ] Module.Dual ℂ F)
    fun f g h ↦ ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x
  have : FiniteDimensional ℝ (StrongDual ℂ F) := Module.Finite.trans ℂ (StrongDual ℂ F)
  have : ProperSpace (StrongDual ℂ F) := FiniteDimensional.proper ℝ (StrongDual ℂ F)
  rw [continuous_iff_seqContinuous]
  intro u x hux
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hux' : Tendsto (fun k ↦ u (ns k)) atTop (𝓝 x) := hux.comp hns
  obtain ⟨C, hC⟩ :=
    Metric.isBounded_range_iff.mp (Metric.isBounded_range_of_tendsto (fun k ↦ u (ns k)) hux')
  have hbdd : ∀ k : ℕ, NormedSpace.dualityMap ℂ (u (ns k)) ∈
      Metric.closedBall (0 : StrongDual ℂ F) (‖u (ns 0)‖ + C) := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, NormedSpace.norm_dualityMap]
    calc ‖u (ns k)‖ ≤ ‖u (ns 0)‖ + ‖u (ns k) - u (ns 0)‖ := norm_le_insert' _ _
      _ = ‖u (ns 0)‖ + dist (u (ns k)) (u (ns 0)) := by rw [dist_eq_norm]
      _ ≤ ‖u (ns 0)‖ + C := add_le_add_right (hC k 0) _
  obtain ⟨g, _, ks, hks, hg_lim⟩ :=
    (isCompact_closedBall (0 : StrongDual ℂ F) (‖u (ns 0)‖ + C)).tendsto_subseq hbdd
  refine ⟨ks, ?_⟩
  have hux'' : Tendsto (fun k ↦ u (ns (ks k))) atTop (𝓝 x) := hux'.comp hks.tendsto_atTop
  have hg_mem : g ∈ TauCeti.dualitySet ℂ x := by
    rw [TauCeti.mem_dualitySet_iff]
    refine ⟨?_, ?_⟩
    · have hdiff : Tendsto
          (fun k ↦ ‖NormedSpace.dualityMap ℂ (u (ns (ks k))) (u (ns (ks k))) - g x‖)
          atTop (𝓝 0) := by
        have hdom : Tendsto
            (fun k ↦ ‖NormedSpace.dualityMap ℂ (u (ns (ks k))) - g‖ * ‖u (ns (ks k))‖ +
              ‖g‖ * ‖u (ns (ks k)) - x‖) atTop (𝓝 0) := by
          have h1 := ((tendsto_iff_norm_sub_tendsto_zero.mp hg_lim).mul hux''.norm).add
            ((tendsto_const_nhds (x := ‖g‖)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hux''))
          simpa using h1
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
        set fk := NormedSpace.dualityMap ℂ (u (ns (ks k)))
        set xk := u (ns (ks k))
        have hsplit : fk xk - g x = (fk - g) xk + g (xk - x) := by
          simp [sub_apply, map_sub]
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add ((fk - g).le_opNorm xk) (g.le_opNorm (xk - x)))
      have heval : Tendsto (fun k ↦ NormedSpace.dualityMap ℂ (u (ns (ks k))) (u (ns (ks k))))
          atTop (𝓝 (g x)) := tendsto_iff_norm_sub_tendsto_zero.mpr hdiff
      have hsq : Tendsto (fun k ↦ ((‖u (ns (ks k))‖ : ℂ) ^ 2)) atTop (𝓝 ((‖x‖ : ℂ) ^ 2)) :=
        ((Complex.continuous_ofReal.comp continuous_norm).pow 2).continuousAt.tendsto.comp hux''
      simp only [NormedSpace.dualityMap_apply_self] at heval
      exact tendsto_nhds_unique heval hsq
    · have hnorm1 : Tendsto (fun k ↦ ‖NormedSpace.dualityMap ℂ (u (ns (ks k)))‖) atTop (𝓝 ‖g‖) :=
        hg_lim.norm
      have hnorm2 : Tendsto (fun k ↦ ‖u (ns (ks k))‖) atTop (𝓝 ‖x‖) := hux''.norm
      simp only [NormedSpace.norm_dualityMap] at hnorm1
      exact tendsto_nhds_unique hnorm1 hnorm2
  rwa [NormedSpace.eq_dualityMap_of_mem_dualitySet hg_mem] at hg_lim

private lemma isSmoothNorm_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace.IsSmoothNorm E] (M : Submodule ℂ E) :
    NormedSpace.IsSmoothNorm M := by
  rw [NormedSpace.isSmoothNorm_iff_forall_dualitySet_subsingleton ℂ]
  intro m f₁ hf₁ f₂ hf₂
  obtain ⟨hf₁m, hf₁n⟩ := TauCeti.mem_dualitySet_iff.mp hf₁
  obtain ⟨hf₂m, hf₂n⟩ := TauCeti.mem_dualitySet_iff.mp hf₂
  obtain ⟨g₁, hg₁_ext, hg₁_norm⟩ := exists_extension_norm_eq (f := f₁)
  obtain ⟨g₂, hg₂_ext, hg₂_norm⟩ := exists_extension_norm_eq (f := f₂)
  have hg₁_mem : g₁ ∈ TauCeti.dualitySet ℂ (m : E) := by
    rw [TauCeti.mem_dualitySet_iff]
    exact ⟨by simpa [hg₁_ext m] using hf₁m, hg₁_norm.trans hf₁n⟩
  have hg₂_mem : g₂ ∈ TauCeti.dualitySet ℂ (m : E) := by
    rw [TauCeti.mem_dualitySet_iff]
    exact ⟨by simpa [hg₂_ext m] using hf₂m, hg₂_norm.trans hf₂n⟩
  have hg_eq : g₁ = g₂ :=
    ((NormedSpace.isSmoothNorm_iff_forall_dualitySet_subsingleton ℂ).mp ‹_› (m : E)) hg₁_mem hg₂_mem
  ext v
  calc f₁ v = g₁ v := (hg₁_ext v).symm
    _ = g₂ v := by rw [hg_eq]
    _ = f₂ v := hg₂_ext v

private lemma surjective_inclusionInDoubleDual_of_finiteDimensional
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ F) := by
  intro Φ
  let Ψ : Module.Dual ℂ (Module.Dual ℂ F) :=
    { toFun := fun f ↦ Φ f.toContinuousLinearMap
      map_add' := fun f g ↦ by
        have h : (f + g).toContinuousLinearMap =
            f.toContinuousLinearMap + g.toContinuousLinearMap := by ext x; rfl
        rw [h, map_add]
      map_smul' := fun c f ↦ by
        have h : (c • f).toContinuousLinearMap = c • f.toContinuousLinearMap := by ext x; rfl
        rw [h, map_smul, RingHom.id_apply] }
  refine ⟨(Module.evalEquiv ℂ F).symm Ψ, ?_⟩
  ext f
  exact Module.apply_evalEquiv_symm_apply ℂ F f.toLinearMap Ψ

private lemma circleAvgSq_intervalIntegrable {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℂ V] (N₀ : Seminorm ℝ V) (hN₀_cont : Continuous N₀) (f : V) :
    IntervalIntegrable (fun θ : ℝ ↦ (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) := by
  have hcont : Continuous (fun θ : ℝ ↦ (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2) :=
    (hN₀_cont.comp ((Complex.continuous_ofReal.mul continuous_const).cexp.smul
      continuous_const)).pow 2
  exact hcont.intervalIntegrable 0 (2 * Real.pi)

private lemma circleAvgSq_periodic {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℂ V] (N₀ : Seminorm ℝ V) (f : V) :
    Function.Periodic (fun θ : ℝ ↦ (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2)
      (2 * Real.pi) := by
  intro θ
  dsimp only
  have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    have h1 : ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

private noncomputable def circleAvgSeminorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (N₀ : Seminorm ℝ V) (hN₀_cont : Continuous N₀) : Seminorm ℝ V where
  toFun f := Real.sqrt ((2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2)
  map_zero' := by simp
  neg' f := by simp
  add_le' f g := by
    have hT : 0 < 2 * Real.pi := by positivity
    set I_fg := ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (f + g))) ^ 2
    set I_f := ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2
    set I_g := ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g)) ^ 2
    have hIf_nn : 0 ≤ I_f := intervalIntegral.integral_nonneg hT.le fun θ _ ↦ sq_nonneg _
    have hIg_nn : 0 ≤ I_g := intervalIntegral.integral_nonneg hT.le fun θ _ ↦ sq_nonneg _
    set A := Real.sqrt ((2 * Real.pi)⁻¹ * I_f)
    set B := Real.sqrt ((2 * Real.pi)⁻¹ * I_g)
    have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg hA_nn hB_nn, ?_⟩
    by_cases hA0 : A = 0
    · have hIf0 : I_f = 0 := by
        have hsq : A ^ 2 = 0 := by rw [hA0]; norm_num
        rw [Real.sq_sqrt (by positivity)] at hsq
        exact (mul_eq_zero.mp hsq).resolve_left (inv_ne_zero hT.ne')
      have hle : I_fg ≤ I_g := by
        refine intervalIntegral.integral_mono_on hT.le
          (circleAvgSq_intervalIntegrable N₀ hN₀_cont (f + g))
          (circleAvgSq_intervalIntegrable N₀ hN₀_cont g) fun θ hθ ↦ ?_
        have hpt : N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (f + g)) ≤
            N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f) +
              N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g) := by
          rw [smul_add]
          exact map_add_le_add N₀ _ _
        have hIf_zero_pt : (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2 = 0 := by
          by_contra hne_pt
          have hpos_pt : 0 < (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2 :=
            lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne_pt)
          have hcont_f : Continuous (fun θ : ℝ ↦
              (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2) :=
            (hN₀_cont.comp ((Complex.continuous_ofReal.mul continuous_const).cexp.smul
              continuous_const)).pow 2
          have hint_pos := intervalIntegral.integral_pos hT hcont_f.continuousOn
            (fun _ _ ↦ sq_nonneg _) ⟨θ, hθ, hpos_pt⟩
          linarith
        have hf0 : N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f) = 0 := sq_eq_zero_iff.mp hIf_zero_pt
        have hle_pt : N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (f + g)) ≤
            N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g) := by linarith
        exact pow_le_pow_left₀ (apply_nonneg N₀ _) hle_pt 2
      calc (2 * Real.pi)⁻¹ * I_fg ≤ (2 * Real.pi)⁻¹ * I_g :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = B ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ = (A + B) ^ 2 := by rw [hA0, zero_add]
    · by_cases hB0 : B = 0
      · have hIg0 : I_g = 0 := by
          have hsq : B ^ 2 = 0 := by rw [hB0]; norm_num
          rw [Real.sq_sqrt (by positivity)] at hsq
          exact (mul_eq_zero.mp hsq).resolve_left (inv_ne_zero hT.ne')
        have hle : I_fg ≤ I_f := by
          refine intervalIntegral.integral_mono_on hT.le
            (circleAvgSq_intervalIntegrable N₀ hN₀_cont (f + g))
            (circleAvgSq_intervalIntegrable N₀ hN₀_cont f) fun θ hθ ↦ ?_
          have hpt : N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (f + g)) ≤
              N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f) +
                N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g) := by
            rw [smul_add]
            exact map_add_le_add N₀ _ _
          have hIg_zero_pt : (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g)) ^ 2 = 0 := by
            by_contra hne_pt
            have hpos_pt : 0 < (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g)) ^ 2 :=
              lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne_pt)
            have hcont_g : Continuous (fun θ : ℝ ↦
                (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g)) ^ 2) :=
              (hN₀_cont.comp ((Complex.continuous_ofReal.mul continuous_const).cexp.smul
                continuous_const)).pow 2
            have hint_pos := intervalIntegral.integral_pos hT hcont_g.continuousOn
              (fun _ _ ↦ sq_nonneg _) ⟨θ, hθ, hpos_pt⟩
            linarith
          have hg0 : N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g) = 0 := sq_eq_zero_iff.mp hIg_zero_pt
          have hle_pt : N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (f + g)) ≤
              N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f) := by linarith
          exact pow_le_pow_left₀ (apply_nonneg N₀ _) hle_pt 2
        calc (2 * Real.pi)⁻¹ * I_fg ≤ (2 * Real.pi)⁻¹ * I_f :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = A ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ = (A + B) ^ 2 := by rw [hB0, add_zero]
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hpt : ∀ θ : ℝ,
            (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (f + g))) ^ 2 ≤
              (1 + B / A) * (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2 +
                (1 + A / B) * (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g)) ^ 2 := by
          intro θ
          set a := N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)
          set b := N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g)
          have htri : N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (f + g)) ≤ a + b := by
            rw [smul_add]; exact map_add_le_add N₀ _ _
          have hsq1 : (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (f + g))) ^ 2 ≤ (a + b) ^ 2 :=
            pow_le_pow_left₀ (apply_nonneg N₀ _) htri 2
          have hcs : 0 ≤ (B * a - A * b) ^ 2 / (A * B) := div_nonneg (sq_nonneg _) (by positivity)
          have hident : (1 + B / A) * a ^ 2 + (1 + A / B) * b ^ 2 - (a + b) ^ 2 =
              (B * a - A * b) ^ 2 / (A * B) := by
            field_simp [hA_pos.ne', hB_pos.ne']
            ring
          linarith
        have hint_le : I_fg ≤ (1 + B / A) * I_f + (1 + A / B) * I_g := by
          have hint_sum : ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((1 + B / A) * (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2 +
                (1 + A / B) * (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g)) ^ 2) =
              (1 + B / A) * I_f + (1 + A / B) * I_g := by
            rw [intervalIntegral.integral_add
              ((circleAvgSq_intervalIntegrable N₀ hN₀_cont f).const_mul _)
              ((circleAvgSq_intervalIntegrable N₀ hN₀_cont g).const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          rw [← hint_sum]
          exact intervalIntegral.integral_mono_on hT.le
            (circleAvgSq_intervalIntegrable N₀ hN₀_cont (f + g))
            (((circleAvgSq_intervalIntegrable N₀ hN₀_cont f).const_mul _).add
              ((circleAvgSq_intervalIntegrable N₀ hN₀_cont g).const_mul _))
            fun θ _ ↦ hpt θ
        have hIf_eq : (2 * Real.pi)⁻¹ * I_f = A ^ 2 := (Real.sq_sqrt (by positivity)).symm
        have hIg_eq : (2 * Real.pi)⁻¹ * I_g = B ^ 2 := (Real.sq_sqrt (by positivity)).symm
        calc (2 * Real.pi)⁻¹ * I_fg
            ≤ (1 + B / A) * ((2 * Real.pi)⁻¹ * I_f) +
                (1 + A / B) * ((2 * Real.pi)⁻¹ * I_g) := by
              nlinarith [inv_nonneg.mpr hT.le]
          _ = (1 + B / A) * A ^ 2 + (1 + A / B) * B ^ 2 := by rw [hIf_eq, hIg_eq]
          _ = (A + B) ^ 2 := by field_simp [hA_pos.ne', hB_pos.ne']; ring
  smul' r f := by
    have hT : 0 < 2 * Real.pi := by positivity
    have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (r • f))) ^ 2 =
        r ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2 := by
      have hfn : ∀ θ : ℝ, (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (r • f))) ^ 2 =
          r ^ 2 * (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2 := by
        intro θ
        rw [smul_comm, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [hfn, intervalIntegral.integral_const_mul]
    change Real.sqrt ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (r • f))) ^ 2) =
      |r| * Real.sqrt ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2)
    rw [hint, ← mul_assoc, mul_comm ((2 * Real.pi)⁻¹) (r ^ 2), mul_assoc,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

private lemma circleAvgSeminorm_complex_smul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (N₀ : Seminorm ℝ V) (hN₀_cont : Continuous N₀) (c : ℂ) (f : V) :
    circleAvgSeminorm N₀ hN₀_cont (c • f) = ‖c‖ * circleAvgSeminorm N₀ hN₀_cont f := by
  by_cases hc : c = 0
  · simp [hc]
  · obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, c = (‖c‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
      ⟨Complex.arg c, (Complex.norm_mul_exp_arg_mul_I c).symm⟩
    have hT : 0 < 2 * Real.pi := by positivity
    let ψ : ℝ → ℝ := fun θ ↦ (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2
    have hψ_cont : Continuous ψ :=
      (hN₀_cont.comp ((Complex.continuous_ofReal.mul continuous_const).cexp.smul
        continuous_const)).pow 2
    have hper : ∀ θ : ℝ, ψ (θ + 2 * Real.pi) = ψ θ := circleAvgSq_periodic N₀ f
    have hint_shift : ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ (θ + φ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ := by
      have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi) ψ φ
      rw [zero_add, add_comm (2 * Real.pi) φ] at h1
      have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := φ) ψ (2 * Real.pi)
      rw [zero_add, add_comm φ (2 * Real.pi), add_comm (2 * Real.pi) φ] at h2
      have h2_per : ∫ θ in (0 : ℝ)..φ, ψ (θ + 2 * Real.pi) = ∫ θ in (0 : ℝ)..φ, ψ θ :=
        intervalIntegral.integral_congr fun θ _ ↦ hper θ
      have hsplit1 : (∫ θ in (0 : ℝ)..φ, ψ θ) + (∫ θ in φ..(2 * Real.pi), ψ θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ :=
        intervalIntegral.integral_add_adjacent_intervals
          (hψ_cont.intervalIntegrable 0 φ) (hψ_cont.intervalIntegrable φ (2 * Real.pi))
      have hsplit2 : (∫ θ in φ..(2 * Real.pi), ψ θ) +
          (∫ θ in (2 * Real.pi)..(φ + 2 * Real.pi), ψ θ) =
          ∫ θ in φ..(φ + 2 * Real.pi), ψ θ :=
        intervalIntegral.integral_add_adjacent_intervals
          (hψ_cont.intervalIntegrable φ (2 * Real.pi))
          (hψ_cont.intervalIntegrable (2 * Real.pi) (φ + 2 * Real.pi))
      linarith
    have hfn : ∀ θ : ℝ, (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (c • f))) ^ 2 =
        ‖c‖ ^ 2 * ψ (θ + φ) := by
      intro θ
      have hsmul : Complex.exp ((θ : ℂ) * Complex.I) • (c • f) =
          ‖c‖ • (Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) • f) := by
        conv_lhs => rw [hφ]
        rw [smul_smul, ← mul_assoc, mul_comm _ (‖c‖ : ℂ), mul_assoc, ← Complex.exp_add]
        have hadd : ((θ + φ : ℝ) : ℂ) * Complex.I =
            (θ : ℂ) * Complex.I + (φ : ℂ) * Complex.I := by push_cast; ring
        rw [hadd, mul_smul]
        rfl
      rw [hsmul, map_smul_eq_mul, Real.norm_of_nonneg (norm_nonneg c), mul_pow]
    change Real.sqrt ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (c • f))) ^ 2) =
      ‖c‖ * Real.sqrt ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ)
    simp_rw [hfn, intervalIntegral.integral_const_mul, hint_shift]
    rw [← mul_assoc, mul_comm ((2 * Real.pi)⁻¹) (‖c‖ ^ 2), mul_assoc,
      Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

private lemma circleAvgSeminorm_bounds {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {N₀ : Seminorm ℝ V} (hN₀_cont : Continuous N₀) {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ f : V, ‖f‖ ≤ N₀ f ∧ N₀ f ≤ (1 + δ) * ‖f‖) (f : V) :
    ‖f‖ ≤ circleAvgSeminorm N₀ hN₀_cont f ∧ circleAvgSeminorm N₀ hN₀_cont f ≤ (1 + δ) * ‖f‖ := by
  have hT : 0 < 2 * Real.pi := by positivity
  have hlow_pt : ∀ θ : ℝ, ‖f‖ ^ 2 ≤
      (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2 := by
    intro θ
    have h1 := (hb (Complex.exp ((θ : ℂ) * Complex.I) • f)).1
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul] at h1
    exact pow_le_pow_left₀ (norm_nonneg f) h1 2
  have hhigh_pt : ∀ θ : ℝ,
      (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2 ≤ ((1 + δ) * ‖f‖) ^ 2 := by
    intro θ
    have h1 := (hb (Complex.exp ((θ : ℂ) * Complex.I) • f)).2
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul] at h1
    exact pow_le_pow_left₀ (apply_nonneg N₀ _) h1 2
  have hint_lower : (2 * Real.pi) * ‖f‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2 := by
    have hconst : ∫ _ in (0 : ℝ)..(2 * Real.pi), ‖f‖ ^ 2 = (2 * Real.pi) * ‖f‖ ^ 2 := by
      simp [sub_zero]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hT.le
      (continuous_const.intervalIntegrable 0 (2 * Real.pi))
      (circleAvgSq_intervalIntegrable N₀ hN₀_cont f) fun θ _ ↦ hlow_pt θ
  have hint_upper : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2 ≤ (2 * Real.pi) * ((1 + δ) * ‖f‖) ^ 2 := by
    have hconst : ∫ _ in (0 : ℝ)..(2 * Real.pi), ((1 + δ) * ‖f‖) ^ 2 =
        (2 * Real.pi) * ((1 + δ) * ‖f‖) ^ 2 := by
      simp [sub_zero]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hT.le (circleAvgSq_intervalIntegrable N₀ hN₀_cont f)
      (continuous_const.intervalIntegrable 0 (2 * Real.pi)) fun θ _ ↦ hhigh_pt θ
  have hrad_nn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hT.le)
      (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
  refine ⟨?_, ?_⟩
  · change ‖f‖ ≤ Real.sqrt ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2)
    have hsq : ‖f‖ ^ 2 ≤ (Real.sqrt ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hrad_nn]
      have hmul := mul_le_mul_of_nonneg_left hint_lower (inv_nonneg.mpr hT.le)
      have hlhs : (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖f‖ ^ 2) = ‖f‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
      linarith
    have hsqrt_nn : 0 ≤ Real.sqrt ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2) := Real.sqrt_nonneg _
    nlinarith [norm_nonneg f]
  · change Real.sqrt ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f)) ^ 2) ≤ (1 + δ) * ‖f‖
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hint_upper (inv_nonneg.mpr hT.le)
    have hrhs : (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ((1 + δ) * ‖f‖) ^ 2) =
        ((1 + δ) * ‖f‖) ^ 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
    linarith

private structure ComplexDualNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  N : Seminorm ℝ (StrongDual ℂ E)
  hdef : N.IsDefinite
  hsmul : ∀ (c : ℂ) (f : StrongDual ℂ E), N (c • f) = ‖c‖ * N f

private structure ComplexDualCarrier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) where
  val : D.N.NormedSpace D.hdef

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : Add (ComplexDualCarrier D) where
  add f g := ⟨f.val + g.val⟩

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : Zero (ComplexDualCarrier D) where
  zero := ⟨0⟩

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : Neg (ComplexDualCarrier D) where
  neg f := ⟨-f.val⟩

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : Sub (ComplexDualCarrier D) where
  sub f g := ⟨f.val - g.val⟩

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : SMul ℕ (ComplexDualCarrier D) where
  smul n f := ⟨n • f.val⟩

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : SMul ℤ (ComplexDualCarrier D) where
  smul n f := ⟨n • f.val⟩

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : AddCommGroup (ComplexDualCarrier D) :=
  Function.Injective.addCommGroup ComplexDualCarrier.val
    (fun _ _ h ↦ congrArg ComplexDualCarrier.mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : SMul ℂ (ComplexDualCarrier D) where
  smul c f := ⟨⟨c • f.val.ofSeminorm⟩⟩

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : Module ℂ (ComplexDualCarrier D) :=
  Function.Injective.module ℂ
    { toFun := fun f : ComplexDualCarrier D ↦ f.val.ofSeminorm
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ congrArg ComplexDualCarrier.mk (Seminorm.NormedSpace.ext h)) (fun _ _ ↦ rfl)

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : Norm (ComplexDualCarrier D) where
  norm f := ‖f.val‖

private theorem complexDualCore {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : NormedSpace.Core ℂ (ComplexDualCarrier D) where
  norm_eq_zero_iff f := by
    change ‖f.val‖ = 0 ↔ f = 0
    rw [norm_eq_zero]
    exact ⟨fun h ↦ congrArg ComplexDualCarrier.mk h, fun h ↦ congrArg ComplexDualCarrier.val h⟩
  norm_triangle f g := norm_add_le f.val g.val
  norm_nonneg f := norm_nonneg f.val
  norm_smul c f := D.hsmul c f.val.ofSeminorm

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : NormedAddCommGroup (ComplexDualCarrier D) :=
  NormedAddCommGroup.ofCore (complexDualCore D)

private noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ComplexDualNorm E) : NormedSpace ℂ (ComplexDualCarrier D) where
  norm_smul_le c f := by
    change D.N (c • f.val.ofSeminorm) ≤ ‖c‖ * D.N f.val.ofSeminorm
    exact (D.hsmul c f.val.ofSeminorm).le

/-- Every finite-dimensional complex normed space admits a `(1 + δ)`-isomorphic embedding into a
finite-dimensional smooth complex Banach space. -/
public lemma exists_finiteDim_smooth_embedding.{u}
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y) (_ : CompleteSpace Y)
      (_ : FiniteDimensional ℂ Y) (_ : NormedSpace.IsSmoothNorm Y)
      (ι : E →L[ℂ] Y),
      Function.Bijective ι ∧
      ∀ u : E, (1 + δ)⁻¹ * ‖u‖ ≤ ‖ι u‖ ∧ ‖ι u‖ ≤ ‖u‖ := by
  obtain ⟨N₀, hN₀_def, hN₀_bounds, _, _, hN₀_luc⟩ :=
    NormedSpace.exists_seminorm_isLocallyUniformlyConvex_le_one_add (E := StrongDual ℂ E) hδ
  have hN₀_cont : Continuous N₀ :=
    seminorm_continuous_of_bound N₀ (by positivity) fun f ↦ (hN₀_bounds f).2
  have hN₀_sc : StrictConvexSpace ℝ (N₀.NormedSpace hN₀_def) := by
    rw [NormedSpace.strictConvexSpace_iff_lovaglia_eq_zero]
    intro x y hlov
    have ht : Tendsto (fun _ : ℕ ↦ NormedSpace.lovaglia x y) atTop (𝓝 0) := by
      rw [hlov]; exact tendsto_const_nhds
    have hlim := (NormedSpace.isLocallyUniformlyConvex_iff_tendsto_lovaglia_zero.mp hN₀_luc)
      x (fun _ ↦ y) ht
    have h0 : ‖x - y‖ = 0 := tendsto_const_nhds_iff.mp hlim
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let N_dual : Seminorm ℝ (StrongDual ℂ E) := circleAvgSeminorm N₀ hN₀_cont
  have hN_dual_bounds := circleAvgSeminorm_bounds hN₀_cont hδ hN₀_bounds
  have hN_dual_equiv : N_dual.IsEquivalentToNorm :=
    ⟨1, 1 + δ, zero_lt_one, by positivity,
      fun f ↦ ⟨by simpa using (hN_dual_bounds f).1, (hN_dual_bounds f).2⟩⟩
  have hN_dual_def : N_dual.IsDefinite := hN_dual_equiv.isDefinite
  let D : ComplexDualNorm E :=
    { N := N_dual, hdef := hN_dual_def, hsmul := circleAvgSeminorm_complex_smul N₀ hN₀_cont }
  have hF_fd : FiniteDimensional ℂ (ComplexDualCarrier D) := by
    let eℂ : ComplexDualCarrier D ≃ₗ[ℂ] StrongDual ℂ E :=
      { toFun := fun f ↦ f.val.ofSeminorm
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦ ⟨Seminorm.NormedSpace.toSeminorm D.N D.hdef f⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Module.Finite.equiv eℂ.symm
  have hF_sc : StrictConvexSpace ℝ (ComplexDualCarrier D) := by
    rw [NormedSpace.strictConvexSpace_iff_lovaglia_eq_zero]
    intro f g hlov
    by_contra hne
    have hne_of : f.val.ofSeminorm ≠ g.val.ofSeminorm := fun h ↦
      hne (congrArg ComplexDualCarrier.mk (Seminorm.NormedSpace.ext h))
    let f₀ : N₀.NormedSpace hN₀_def :=
      Seminorm.NormedSpace.toSeminorm N₀ hN₀_def f.val.ofSeminorm
    let g₀ : N₀.NormedSpace hN₀_def :=
      Seminorm.NormedSpace.toSeminorm N₀ hN₀_def g.val.ofSeminorm
    have h0_ne : f₀ ≠ g₀ := fun h ↦
      hne_of (congrArg (Seminorm.NormedSpace.ofSeminorm (N := N₀)) h)
    have h0_pos : 0 < NormedSpace.lovaglia f₀ g₀ := by
      have hnn := NormedSpace.lovaglia_nonneg f₀ g₀
      refine lt_of_le_of_ne hnn fun h0 ↦ h0_ne ?_
      exact (NormedSpace.strictConvexSpace_iff_lovaglia_eq_zero.mp hN₀_sc) f₀ g₀ h0.symm
    have hT : 0 < 2 * Real.pi := by positivity
    let φ : ℝ → ℝ := fun θ ↦
      2 * (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f.val.ofSeminorm)) ^ 2 +
        2 * (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g.val.ofSeminorm)) ^ 2 -
        (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (f + g).val.ofSeminorm)) ^ 2
    have hφ_cont : Continuous φ := by
      dsimp only [φ]
      fun_prop
    have hφ_nn : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), 0 ≤ φ θ := by
      intro θ _
      let uθ : N₀.NormedSpace hN₀_def :=
        Seminorm.NormedSpace.toSeminorm N₀ hN₀_def
          (Complex.exp ((θ : ℂ) * Complex.I) • f.val.ofSeminorm)
      let vθ : N₀.NormedSpace hN₀_def :=
        Seminorm.NormedSpace.toSeminorm N₀ hN₀_def
          (Complex.exp ((θ : ℂ) * Complex.I) • g.val.ofSeminorm)
      have hnn := NormedSpace.lovaglia_nonneg uθ vθ
      have hfg_of : (f + g).val.ofSeminorm = f.val.ofSeminorm + g.val.ofSeminorm := rfl
      dsimp only [φ]
      rw [hfg_of, smul_add]
      simpa [NormedSpace.lovaglia_def, uθ, vθ] using hnn
    have hφ_pos0 : 0 < φ 0 := by
      have hfg_of : (f + g).val.ofSeminorm = f.val.ofSeminorm + g.val.ofSeminorm := rfl
      dsimp only [φ]
      rw [hfg_of]
      simpa [NormedSpace.lovaglia_def, f₀, g₀] using h0_pos
    have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ :=
      intervalIntegral.integral_pos hT hφ_cont.continuousOn hφ_nn
        ⟨0, Set.left_mem_Icc.mpr hT.le, hφ_pos0⟩
    have hnorm_sq : ∀ h : ComplexDualCarrier D,
        ‖h‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • h.val.ofSeminorm)) ^ 2 := by
      intro h
      change (Real.sqrt ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • h.val.ofSeminorm)) ^ 2)) ^ 2 = _
      exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hT.le)
        (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _))
    have hlov_eq : NormedSpace.lovaglia f g =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ := by
      rw [NormedSpace.lovaglia_def, hnorm_sq f, hnorm_sq g, hnorm_sq (f + g)]
      have hlin : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ =
          2 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • f.val.ofSeminorm)) ^ 2) +
          2 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • g.val.ofSeminorm)) ^ 2) -
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (N₀ (Complex.exp ((θ : ℂ) * Complex.I) • (f + g).val.ofSeminorm)) ^ 2 := by
        dsimp only [φ]
        rw [intervalIntegral.integral_sub
          (((circleAvgSq_intervalIntegrable N₀ hN₀_cont f.val.ofSeminorm).const_mul 2).add
            ((circleAvgSq_intervalIntegrable N₀ hN₀_cont g.val.ofSeminorm).const_mul 2))
          (circleAvgSq_intervalIntegrable N₀ hN₀_cont (f + g).val.ofSeminorm),
          intervalIntegral.integral_add
            ((circleAvgSq_intervalIntegrable N₀ hN₀_cont f.val.ofSeminorm).const_mul 2)
            ((circleAvgSq_intervalIntegrable N₀ hN₀_cont g.val.ofSeminorm).const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hlin]
      ring
    have hlov_pos : 0 < NormedSpace.lovaglia f g := by
      rw [hlov_eq]
      exact mul_pos (inv_pos.mpr hT) hint_pos
    linarith
  have hSmoothY : NormedSpace.IsSmoothNorm (StrongDual ℂ (ComplexDualCarrier D)) :=
    (NormedSpace.strictConvexSpace_iff_isSmoothNorm_strongDual
      (surjective_inclusionInDoubleDual_of_finiteDimensional (ComplexDualCarrier D))).mp hF_sc
  have hDualF_fd : FiniteDimensional ℂ (StrongDual ℂ (ComplexDualCarrier D)) :=
    Module.Finite.of_injective
      (ContinuousLinearMap.coeLM ℂ :
        StrongDual ℂ (ComplexDualCarrier D) →ₗ[ℂ] Module.Dual ℂ (ComplexDualCarrier D))
      fun f g h ↦ ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun h x
  let ι_lin : E →ₗ[ℂ] StrongDual ℂ (ComplexDualCarrier D) :=
    { toFun := fun u ↦
        let ev_u : ComplexDualCarrier D →ₗ[ℂ] ℂ :=
          { toFun := fun f ↦ f.val.ofSeminorm u
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        { toLinearMap := ev_u
          cont := LinearMap.continuous_of_finiteDimensional ev_u }
      map_add' := fun u v ↦ by ext f; exact map_add f.val.ofSeminorm u v
      map_smul' := fun c u ↦ by ext f; exact map_smul f.val.ofSeminorm c u }
  let ι : E →L[ℂ] StrongDual ℂ (ComplexDualCarrier D) :=
    { toLinearMap := ι_lin
      cont := LinearMap.continuous_of_finiteDimensional ι_lin }
  have hι_bounds : ∀ u : E, (1 + δ)⁻¹ * ‖u‖ ≤ ‖ι u‖ ∧ ‖ι u‖ ≤ ‖u‖ := by
    intro u
    refine ⟨?_, ?_⟩
    · by_cases hu : u = 0
      · simp [hu]
      · obtain ⟨f₀, hf₀_norm, hf₀_apply⟩ := exists_dual_vector ℂ u (norm_ne_zero_iff.mpr hu)
        let f : ComplexDualCarrier D := ⟨Seminorm.NormedSpace.toSeminorm D.N D.hdef f₀⟩
        have hf_norm : ‖f‖ ≤ 1 + δ := by
          change D.N f₀ ≤ 1 + δ
          have hbd := (hN_dual_bounds f₀).2
          rw [hf₀_norm, mul_one] at hbd
          exact hbd
        have h1 : ‖u‖ ≤ ‖ι u‖ * (1 + δ) := by
          calc ‖u‖ = ‖(‖u‖ : ℂ)‖ := by simp
            _ = ‖f₀ u‖ := (congrArg norm hf₀_apply).symm
            _ = ‖ι u f‖ := rfl
            _ ≤ ‖ι u‖ * ‖f‖ := (ι u).le_opNorm f
            _ ≤ ‖ι u‖ * (1 + δ) := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun f ↦ ?_
      change ‖f.val.ofSeminorm u‖ ≤ ‖u‖ * D.N f.val.ofSeminorm
      calc ‖f.val.ofSeminorm u‖ ≤ ‖f.val.ofSeminorm‖ * ‖u‖ := f.val.ofSeminorm.le_opNorm u
        _ ≤ D.N f.val.ofSeminorm * ‖u‖ :=
            mul_le_mul_of_nonneg_right (hN_dual_bounds f.val.ofSeminorm).1 (norm_nonneg u)
        _ = ‖u‖ * D.N f.val.ofSeminorm := by ring
  have hι_inj : Function.Injective ι := by
    change Function.Injective ι.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    change ι u = 0 at hu
    have h0 : ‖ι u‖ = 0 := by simp [hu]
    have h1 := (hι_bounds u).1
    rw [h0] at h1
    have h2 : ‖u‖ ≤ 0 := by
      have hpos : (0 : ℝ) < (1 + δ)⁻¹ := inv_pos.mpr (by positivity)
      nlinarith [norm_nonneg u]
    exact norm_eq_zero.mp (le_antisymm h2 (norm_nonneg u))
  have hι_bij : Function.Bijective ι := by
    have hfin_dual_eq : ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
        [FiniteDimensional ℂ V], Module.finrank ℂ (StrongDual ℂ V) = Module.finrank ℂ V := by
      intro V _ _ _
      rw [(LinearMap.toContinuousLinearMap : Module.Dual ℂ V ≃ₗ[ℂ] StrongDual ℂ V).symm.finrank_eq,
        Subspace.dual_finrank_eq]
    have hfin_eq : Module.finrank ℂ (ComplexDualCarrier D) = Module.finrank ℂ E := by
      let eℂ : ComplexDualCarrier D ≃ₗ[ℂ] StrongDual ℂ E :=
        { toFun := fun f ↦ f.val.ofSeminorm
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun f ↦ ⟨Seminorm.NormedSpace.toSeminorm D.N D.hdef f⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [eℂ.finrank_eq, hfin_dual_eq E]
    have hfin_dual :
        Module.finrank ℂ (StrongDual ℂ (ComplexDualCarrier D)) = Module.finrank ℂ E := by
      rw [hfin_dual_eq (ComplexDualCarrier D), hfin_eq]
    exact ⟨hι_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := ι.toLinearMap) hfin_dual.symm).mp hι_inj⟩
  exact ⟨StrongDual ℂ (ComplexDualCarrier D), inferInstance, inferInstance, inferInstance,
    hDualF_fd, hSmoothY, ι, hι_bij, hι_bounds⟩

/-- Every finite-dimensional complex normed space admits a continuous conjugate-homogeneous
approximate duality map `J : E → StrongDual ℂ E` to arbitrary precision `ε > 0`. -/
public lemma exists_smooth_complex_dualityMap
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : E → StrongDual ℂ E,
      Continuous J ∧
      J 0 = 0 ∧
      (∀ (c : ℂ) (u : E), J (c • u) = star c • J u) ∧
      (∀ u : E, ‖J u‖ ≤ (1 + ε) * ‖u‖) ∧
      (∀ u : E, ‖J u u - (‖u‖ : ℂ) ^ 2‖ ≤ ε * ‖u‖ ^ 2) := by
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_sq : (1 + δ) ^ 2 ≤ 1 + ε := by
    have h1 : δ ≤ ε / 4 := min_le_left _ _
    have h2 : δ ≤ 1 / 2 := min_le_right _ _
    nlinarith
  obtain ⟨Y, _, _, _, hY_fd, _, ι, _, hι_bounds⟩ := exists_finiteDim_smooth_embedding E hδ_pos
  let J : E → StrongDual ℂ E := fun u ↦ (NormedSpace.dualityMap ℂ (ι u)).comp ι
  refine ⟨J, ?_, ?_, ?_, ?_, ?_⟩
  · have hcont_dmap : Continuous (NormedSpace.dualityMap ℂ : Y → StrongDual ℂ Y) :=
      continuous_dualityMap_of_finiteDimensional Y
    exact (ContinuousLinearMap.compL ℂ E Y ℂ).continuous₂.comp
      ((hcont_dmap.comp ι.continuous).prodMk (continuous_const (y := ι)))
  · ext v
    change NormedSpace.dualityMap ℂ (ι 0) (ι v) = 0
    simp
  · intro c u
    ext v
    change NormedSpace.dualityMap ℂ (ι (c • u)) (ι v) =
      star c * NormedSpace.dualityMap ℂ (ι u) (ι v)
    rw [map_smul, NormedSpace.dualityMap_smul, smul_apply, smul_eq_mul]
  · intro u
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖NormedSpace.dualityMap ℂ (ι u) (ι v)‖ ≤ (1 + ε) * ‖u‖ * ‖v‖
    calc ‖NormedSpace.dualityMap ℂ (ι u) (ι v)‖
        ≤ ‖NormedSpace.dualityMap ℂ (ι u)‖ * ‖ι v‖ :=
          (NormedSpace.dualityMap ℂ (ι u)).le_opNorm (ι v)
      _ = ‖ι u‖ * ‖ι v‖ := by rw [NormedSpace.norm_dualityMap]
      _ ≤ ‖u‖ * ‖v‖ := mul_le_mul (hι_bounds u).2 (hι_bounds v).2 (norm_nonneg _) (norm_nonneg u)
      _ ≤ (1 + ε) * ‖u‖ * ‖v‖ := by
          nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  · intro u
    have hself : J u u = ((‖ι u‖ : ℂ) ^ 2) := NormedSpace.dualityMap_apply_self (ι u)
    rw [hself]
    have hdiff : ((‖ι u‖ : ℂ) ^ 2) - ((‖u‖ : ℂ) ^ 2) =
        (-((‖u‖ ^ 2 - ‖ι u‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hdiff, norm_neg, Complex.norm_real, Real.norm_of_nonneg]
    · have h1 := (hι_bounds u).1
      have h2 := (hι_bounds u).2
      have hmul : ‖u‖ ≤ (1 + δ) * ‖ι u‖ := by
        rwa [inv_mul_le_iff₀ (by positivity)] at h1
      have hsq1 : ‖u‖ ^ 2 ≤ (1 + ε) * ‖ι u‖ ^ 2 := by
        have hsq0 : ‖u‖ ^ 2 ≤ (1 + δ) ^ 2 * ‖ι u‖ ^ 2 := by
          nlinarith [norm_nonneg u, norm_nonneg (ι u)]
        nlinarith [sq_nonneg ‖ι u‖]
      have hsq2 : ‖ι u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg (ι u), norm_nonneg u]
      nlinarith
    · have h2 := (hι_bounds u).2
      nlinarith [norm_nonneg (ι u), norm_nonneg u]

/-- Any two unit vectors in a complex normed space can be joined by a continuous path on the
unit sphere. -/
public lemma exists_unitSphere_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ f : ℝ → E, Continuous f ∧ f 0 = x ∧ f 1 = y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ = 1 := by
  by_cases hlin : ∃ c : ℂ, y = c • x
  · obtain ⟨c, rfl⟩ := hlin
    have hc_norm : ‖c‖ = 1 := by
      rw [norm_smul, hx, mul_one] at hy
      exact hy
    let α : ℝ := Complex.arg c
    have hc_eq : Complex.exp ((α : ℂ) * Complex.I) = c := by
      have h := Complex.norm_mul_exp_arg_mul_I c
      rw [hc_norm, Complex.ofReal_one, one_mul] at h
      exact h
    refine ⟨fun t : ℝ ↦ Complex.exp (((t * α : ℝ) : ℂ) * Complex.I) • x, ?_, ?_, ?_, ?_⟩
    · exact ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
        continuous_const).cexp.smul continuous_const
    · simp
    · simp [hc_eq]
    · intro t _
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, hx, mul_one]
  · push Not at hlin
    let τ : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
    have hτ_cont : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
    let g : ℝ → E := fun t ↦ ((1 - τ t : ℝ) : ℂ) • x + (τ t : ℂ) • y
    have hg_cont : Continuous g :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub hτ_cont)).smul continuous_const).add
        ((Complex.continuous_ofReal.comp hτ_cont).smul continuous_const)
    have hg_nz : ∀ t : ℝ, g t ≠ 0 := by
      intro t h0
      by_cases ht_zero : τ t = 0
      · have hg0 : g t = x := by simp [g, ht_zero]
        rw [hg0] at h0
        rw [h0, norm_zero] at hx
        linarith
      · have ht_ne : (τ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_zero
        have hy_eq : y = (-((1 - τ t : ℝ) : ℂ) / (τ t : ℂ)) • x := by
          have h1 : (τ t : ℂ) • y = (-((1 - τ t : ℝ) : ℂ)) • x := by
            have hsum : ((1 - τ t : ℝ) : ℂ) • x + (τ t : ℂ) • y = 0 := h0
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_right hsum
          calc y = (τ t : ℂ)⁻¹ • ((τ t : ℂ) • y) := by
                rw [smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
            _ = (τ t : ℂ)⁻¹ • ((-((1 - τ t : ℝ) : ℂ)) • x) := by rw [h1]
            _ = (-((1 - τ t : ℝ) : ℂ) / (τ t : ℂ)) • x := by rw [smul_smul, div_eq_inv_mul]
        exact hlin _ hy_eq
    refine ⟨fun t : ℝ ↦ (‖g t‖⁻¹ : ℝ) • g t, ?_, ?_, ?_, ?_⟩
    · exact ((continuous_norm.comp hg_cont).inv₀
        fun t ↦ norm_ne_zero_iff.mpr (hg_nz t)).smul hg_cont
    · have h0 : g 0 = x := by simp [g, τ]
      simp [h0, hx]
    · have h1 : g 1 = y := by simp [g, τ]
      simp [h1, hy]
    · intro t _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg_nz t))]

/-- A complex vector space of rank at least `2` admits a finite-dimensional submodule of rank at
least `2`. -/
public lemma exists_finDim_rank_ge_two {E : Type*} [AddCommGroup E] [Module ℂ E]
    (hdim : 2 ≤ Module.rank ℂ E) :
    ∃ M₀ : Submodule ℂ E, FiniteDimensional ℂ M₀ ∧ 2 ≤ Module.rank ℂ M₀ := by
  have h1 : (1 : Cardinal) < Module.rank ℂ E := lt_of_lt_of_le (by norm_num) hdim
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (by positivity)
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : E)
  have hspan_ne : Submodule.span ℂ ({v₁} : Set E) ≠ ⊤ := by
    intro htop
    have hrk : Module.rank ℂ E ≤ 1 := by
      calc Module.rank ℂ E = Module.rank ℂ (⊤ : Submodule ℂ E) := (rank_top ℂ E).symm
        _ = Module.rank ℂ (Submodule.span ℂ ({v₁} : Set E)) := by rw [htop]
        _ ≤ Cardinal.mk ({v₁} : Set E) := rank_span_le _
        _ = 1 := by simp
    exact not_le_of_gt h1 hrk
  have hex : ∃ v₂ : E, v₂ ∉ Submodule.span ℂ ({v₁} : Set E) := by
    by_contra hall
    push Not at hall
    exact hspan_ne (eq_top_iff.mpr fun v _ ↦ hall v)
  obtain ⟨v₂, hv₂⟩ := hex
  let M₀ : Submodule ℂ E := Submodule.span ℂ ({v₁, v₂} : Set E)
  have hfd : FiniteDimensional ℂ M₀ := FiniteDimensional.span_of_finite ℂ (by simp)
  let w : Fin 2 → M₀ := fun i ↦ ⟨![v₁, v₂] i, Submodule.subset_span (by fin_cases i <;> simp)⟩
  have hli_M : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : c 0 • v₁ + c 1 • v₂ = 0 := by
      simpa [w, Fin.sum_univ_two] using congrArg Subtype.val hc
    have hc1 : c 1 = 0 := by
      by_contra hc1_ne
      have hv2 : v₂ ∈ Submodule.span ℂ ({v₁} : Set E) := by
        have heq : v₂ = (-(c 0 / c 1)) • v₁ := by
          have h1' : c 1 • v₂ = (-c 0) • v₁ := by
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_right hval
          calc v₂ = (c 1)⁻¹ • (c 1 • v₂) := by rw [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul]
            _ = (c 1)⁻¹ • ((-c 0) • v₁) := by rw [h1']
            _ = (-(c 0 / c 1)) • v₁ := by rw [smul_smul]; congr 1; ring
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₁))
      exact hv₂ hv2
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at hval
      exact hval.resolve_right hv₁
    intro i
    fin_cases i <;> assumption
  have hrk2 : 2 ≤ Module.rank ℂ M₀ := by
    have hfin : 2 ≤ Module.finrank ℂ M₀ := by
      simpa using hli_M.fintype_card_le_finrank
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hfin
  exact ⟨M₀, hfd, hrk2⟩

/-- Any vector `x` in a complex vector space of rank at least `2` lies in a finite-dimensional
submodule of rank at least `2`. -/
public lemma exists_finDim_rank_ge_two_containing {E : Type*} [AddCommGroup E] [Module ℂ E]
    (hdim : 2 ≤ Module.rank ℂ E) (x : E) :
    ∃ M₀ : Submodule ℂ E, x ∈ M₀ ∧ FiniteDimensional ℂ M₀ ∧ 2 ≤ Module.rank ℂ M₀ := by
  by_cases hx : x = 0
  · obtain ⟨M₀, hfd, hrk⟩ := exists_finDim_rank_ge_two hdim
    exact ⟨M₀, hx ▸ M₀.zero_mem, hfd, hrk⟩
  · have h1 : (1 : Cardinal) < Module.rank ℂ E := lt_of_lt_of_le (by norm_num) hdim
    have hspan_ne : Submodule.span ℂ ({x} : Set E) ≠ ⊤ := by
      intro htop
      have hrk : Module.rank ℂ E ≤ 1 := by
        calc Module.rank ℂ E = Module.rank ℂ (⊤ : Submodule ℂ E) := (rank_top ℂ E).symm
          _ = Module.rank ℂ (Submodule.span ℂ ({x} : Set E)) := by rw [htop]
          _ ≤ Cardinal.mk ({x} : Set E) := rank_span_le _
          _ = 1 := by simp
      exact not_le_of_gt h1 hrk
    obtain ⟨v₂, hv₂⟩ : ∃ v₂ : E, v₂ ∉ Submodule.span ℂ ({x} : Set E) := by
      by_contra hall
      push Not at hall
      exact hspan_ne (eq_top_iff.mpr fun v _ ↦ hall v)
    let M₀ : Submodule ℂ E := Submodule.span ℂ ({x, v₂} : Set E)
    have hfd : FiniteDimensional ℂ M₀ := FiniteDimensional.span_of_finite ℂ (by simp)
    let w : Fin 2 → M₀ := fun i ↦ ⟨![x, v₂] i, Submodule.subset_span (by fin_cases i <;> simp)⟩
    have hli_M : LinearIndependent ℂ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval : c 0 • x + c 1 • v₂ = 0 := by
        simpa [w, Fin.sum_univ_two] using congrArg Subtype.val hc
      have hc1 : c 1 = 0 := by
        by_contra hc1_ne
        have hv2 : v₂ ∈ Submodule.span ℂ ({x} : Set E) := by
          have heq : v₂ = (-(c 0 / c 1)) • x := by
            have h1' : c 1 • v₂ = (-c 0) • x := by
              rw [neg_smul]
              exact eq_neg_of_add_eq_zero_right hval
            calc v₂ = (c 1)⁻¹ • (c 1 • v₂) := by rw [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul]
              _ = (c 1)⁻¹ • ((-c 0) • x) := by rw [h1']
              _ = (-(c 0 / c 1)) • x := by rw [smul_smul]; congr 1; ring
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
        exact hv₂ hv2
      have hc0 : c 0 = 0 := by
        rw [hc1, zero_smul, add_zero, smul_eq_zero] at hval
        exact hval.resolve_right hx
      intro i
      fin_cases i <;> assumption
    have hrk2 : 2 ≤ Module.rank ℂ M₀ := by
      have hfin : 2 ≤ Module.finrank ℂ M₀ := by
        simpa using hli_M.fintype_card_le_finrank
      rw [← Module.finrank_eq_rank]
      exact_mod_cast hfin
    exact ⟨M₀, Submodule.subset_span (by simp), hfd, hrk2⟩

/-- Adjoining the image of a finite-dimensional submodule `M` under a `ℂ`-linear endomorphism
yields a finite-dimensional submodule `M' ≥ M` containing `Φ '' M`. -/
public lemma exists_finDim_image_sup {E : Type*} [AddCommGroup E] [Module ℂ E]
    (M : Submodule ℂ E) [FiniteDimensional ℂ M] (Φ : E →ₛₗ[RingHom.id ℂ] E) :
    ∃ M' : Submodule ℂ E, M ≤ M' ∧ (∀ m ∈ M, Φ m ∈ M') ∧ FiniteDimensional ℂ M' := by
  let b := Module.finBasis ℂ M
  let S : Set E := Set.range fun i ↦ Φ (b i)
  let M' : Submodule ℂ E := M ⊔ Submodule.span ℂ S
  have hS_fin : S.Finite := Set.finite_range _
  have hspan_fd : FiniteDimensional ℂ (Submodule.span ℂ S) :=
    FiniteDimensional.span_of_finite ℂ hS_fin
  refine ⟨M', le_sup_left, fun m hm ↦ ?_, inferInstance⟩
  apply Submodule.mem_sup_right
  have hm_eq : ∑ i, b.repr ⟨m, hm⟩ i • (b i : E) = m := by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨m, hm⟩)
    push_cast at h1
    exact h1
  rw [← hm_eq, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Adjoining the image of a finite-dimensional submodule `M` under a `ℂ`-antilinear endomorphism
yields a finite-dimensional submodule `M' ≥ M` containing `A '' M`. -/
public lemma exists_finDim_antilinear_image_sup {E : Type*} [AddCommGroup E] [Module ℂ E]
    (M : Submodule ℂ E) [FiniteDimensional ℂ M] (A : E →ₛₗ[starRingEnd ℂ] E) :
    ∃ M' : Submodule ℂ E, M ≤ M' ∧ (∀ m ∈ M, A m ∈ M') ∧ FiniteDimensional ℂ M' := by
  let b := Module.finBasis ℂ M
  let S : Set E := Set.range fun i ↦ A (b i)
  let M' : Submodule ℂ E := M ⊔ Submodule.span ℂ S
  have hS_fin : S.Finite := Set.finite_range _
  have hspan_fd : FiniteDimensional ℂ (Submodule.span ℂ S) :=
    FiniteDimensional.span_of_finite ℂ hS_fin
  refine ⟨M', le_sup_left, fun m hm ↦ ?_, inferInstance⟩
  apply Submodule.mem_sup_right
  have hm_eq : ∑ i, b.repr ⟨m, hm⟩ i • (b i : E) = m := by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨m, hm⟩)
    push_cast at h1
    exact h1
  rw [← hm_eq, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smulₛₗ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end FiniteDimSmoothRenorming

end Papers.arxiv_2508_04347
