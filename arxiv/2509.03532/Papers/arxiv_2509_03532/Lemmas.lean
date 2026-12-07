/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, Rajesh
   Hossain, "The Bohr inequality for vector-valued holomorphic functions with lacunary series in
   complex Banach spaces", arXiv:2509.03532, https://arxiv.org/abs/2509.03532. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachHolomorphic.Analyticity
public import PaperLib.Analysis.BanachHolomorphic.CoefficientBounds
public import PaperLib.Analysis.BanachHolomorphic.Schwarz
public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import Papers.arxiv_2509_03532.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Key Lemmas and Extremal Builders for `arxiv-2509.03532`

Formalizes the sound upstream lemmas from Sections 1.4, 2, and 3 of Sabir Ahammed, Molla Basir
Ahamed, and Rajesh Hossain, *The Bohr inequality for vector-valued holomorphic functions with
lacunary series in complex Banach spaces* (`arXiv:2509.03532`):

* Generalized Schwarz lemma `(1.4)` (`Schwarz-k`): `schwarz_order_bound`.
* Lemma A (Banach Schwarz–Pick inequality and sharpness): `lemma_A`, `lemma_A_sharp`.
* Lemma B (`lem-power-estimate`): `lemma_B`, `rpow_le_one_sub_mul`.
* Lemma C (1D Liu–Liu–Ponnusamy weighted tail inequality): `lemma_C`.
* Homogeneous Fréchet Taylor expansion `(2.1)` (`hasSum_taylorHomogPoly`), Wiener vector
  coefficient bound `(4.1)` (`norm_taylorHomogPoly_le_one_sub_sq`), and difference estimate
  `(4.2)` (`norm_comp_sub_zero_le`).
* Shared coordinate-lift and Schwarz-mapping builders (`coordSingle`, `coordPowSchwarz`,
  `oneDimLift`) and standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2509_03532

section UpstreamLemmas

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Generalized Schwarz lemma `(1.4)` (`Schwarz-k`, lines 465–470): if `v : B_X → B_Y` is a
Schwarz mapping into a complex Banach space `Y` with a zero of order `k` at `0`, then
`‖v z‖ ≤ ‖z‖ ^ k` for all `z ∈ B_X`. -/
theorem schwarz_order_bound [CompleteSpace Y] {v : X → Y} {k : ℕ}
    (hv : Complex.IsBanachSchwarzMap v) (hord : Complex.HasZeroOrderAt v k)
    {z : X} (hz : z ∈ ball 0 1) :
    ‖v z‖ ≤ ‖z‖ ^ k :=
  hv.norm_le_pow_of_hasZeroOrderAt hord hz

/-- **Lemma A** (lines 636–640, with the intended RHS `‖f 0‖` matching the cited Chen–Hamada–
Ponnusamy–Vijayakumar theorem and the paper's proofs): if `f ∈ ℋ(B_X, closedBall 0 1)`, then
`‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖)` for all `z ∈ B_X`. -/
theorem lemma_A {f : X → Y} (hf : IsBoundedHolomorphic f) {z : X} (hz : z ∈ ball 0 1) :
    ‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) := by
  have ⟨hdiff, hmaps⟩ := isBoundedHolomorphic_iff.mp hf
  exact Complex.norm_le_add_norm_zero_div_one_add_mul hdiff hmaps hz

/-- Sharpness of **Lemma A** (line 641): for nontrivial complex normed spaces `X, Y`, every
`a ∈ [0, 1]`, and every `z ∈ B_X`, equality is attained by a holomorphic map
`B_X → closedBall 0 1`. -/
theorem lemma_A_sharp [Nontrivial X] [Nontrivial Y] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {z : X} (hz : z ∈ ball 0 1) :
    ∃ f : X → Y, IsBoundedHolomorphic f ∧ ‖f 0‖ = a ∧
      ‖f z‖ = (a + ‖z‖) / (1 + a * ‖z‖) := by
  rcases ha1.lt_or_eq with ha1_lt | rfl
  · obtain ⟨f, hdiff, hmaps, h0, hz_eq⟩ :=
      Complex.exists_mapsTo_ball_norm_zero_eq_and_norm_eq (E := X) (F := Y) ha0 ha1_lt hz
    exact ⟨f, isBoundedHolomorphic_iff.mpr ⟨hdiff, hmaps.mono_right ball_subset_closedBall⟩,
      h0, hz_eq⟩
  · obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
    let u : Y := ‖y₀‖⁻¹ • y₀
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]
    refine ⟨fun _ ↦ u, isBoundedHolomorphic_iff.mpr ⟨differentiableOn_const u, fun _ _ ↦ ?_⟩,
      hu, ?_⟩
    · rw [mem_closedBall_zero_iff, hu]
    · rw [hu, one_mul, div_self (by positivity)]

/-- Concavity inequality `u ^ p ≤ 1 - p * (1 - u)` for `p ∈ (0, 1]` and `u ≥ 0`. -/
theorem rpow_le_one_sub_mul {p u : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hu0 : 0 ≤ u) :
    u ^ p ≤ 1 - p * (1 - u) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h := Real.geom_mean_le_arith_mean2_weighted hp0.le h1p hu0 zero_le_one
    (add_sub_cancel p 1)
  rw [Real.one_rpow, mul_one, mul_one] at h
  linarith

/-- **Lemma B** (`lem-power-estimate`, line 643): for `p ∈ (0, 1]` and `u ∈ [0, 1)`,
`(1 - u ^ p) / (1 - u) ≥ p`. -/
theorem lemma_B {p u : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    p ≤ (1 - u ^ p) / (1 - u) := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu1
  rw [le_div_iff₀ hpos]
  linarith [rpow_le_one_sub_mul hp0 hp1 hu0]

/-- **Lemma C** (lines 648–654, Liu–Liu–Ponnusamy weighted tail inequality for `f ∈ ℬ`): for
`f : ℂ → ℂ` holomorphic on `ball 0 1` with `‖f z‖ ≤ 1`, `N ≥ 1`, `k = (N - 1) / 2`, and
`r ∈ [0, 1)`, the refined Bohr–Rogosinski sum is bounded by `(1 - ‖f 0‖^2) * r^N / (1 - r)`. -/
theorem lemma_C {f : ℂ → ℂ} (hf : IsBoundedHolomorphic f) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' s : ℕ, ‖Complex.taylorCoeffAtZero f (s + N)‖ * r ^ (s + N)) +
        (if (N - 1) / 2 = 0 then (0 : ℝ) else 1) *
          (∑ s ∈ Finset.Icc 1 ((N - 1) / 2), ‖Complex.taylorCoeffAtZero f s‖ ^ 2) *
          (r ^ N / (1 - r)) +
        (1 / (1 + ‖f 0‖) + r / (1 - r)) *
          (∑' s : ℕ, ‖Complex.taylorCoeffAtZero f (s + (N - 1) / 2 + 1)‖ ^ 2 *
            r ^ (2 * (s + (N - 1) / 2 + 1))) ≤
      (1 - ‖f 0‖ ^ 2) * (r ^ N / (1 - r)) := by
  have ⟨hdiff, hmaps⟩ := isBoundedHolomorphic_iff.mp hf
  have h := Complex.tsum_norm_taylorCoeff_mul_pow_add_le hdiff hmaps hN hr0 hr1
  have hcoeff : ∀ k : ℕ, ‖Complex.taylorCoeffAtZero f k‖ =
      ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ := fun k ↦ by
    rw [Complex.taylorCoeffAtZero_def, div_eq_inv_mul]
  simpa only [hcoeff] using h

/-- Elementary real inequality used in the proof of Theorem 2.1 (`Thm-4.1`): for `p ∈ (0, 2]`,
`b ∈ [0, 1]`, and `x ∈ [0, 1)`,
`((b + x) / (1 + b * x)) ^ p + (1 - b^2) * (p / 2) * ((1 - x) / (1 + x)) ≤ 1`. -/
theorem real_aux_bound {p b x : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ((b + x) / (1 + b * x)) ^ p + (1 - b ^ 2) * (p / 2) * ((1 - x) / (1 + x)) ≤ 1 := by
  set u : ℝ := (b + x) / (1 + b * x)
  have hden : 0 < 1 + b * x := by positivity
  have hu0 : 0 ≤ u := div_nonneg (by positivity) hden.le
  have hpow : (u ^ 2) ^ (p / 2) = u ^ p := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0]
    ring_nf
  have hconc : u ^ p ≤ 1 - (p / 2) * (1 - u ^ 2) := by
    rw [← hpow]
    exact rpow_le_one_sub_mul (by linarith) (by linarith) (sq_nonneg u)
  have h1u2 : 1 - u ^ 2 = (1 - b ^ 2) * (1 - x ^ 2) / (1 + b * x) ^ 2 := by
    dsimp only [u]
    field_simp [hden.ne']
    ring
  have h1x_pos : 0 < 1 + x := by linarith
  have hden_le : (1 + b * x) ^ 2 ≤ (1 + x) ^ 2 := by
    have h1 : 1 + b * x ≤ 1 + x := by nlinarith
    exact pow_le_pow_left₀ hden.le h1 2
  have hfrac : (1 - x) / (1 + x) ≤ (1 - x ^ 2) / (1 + b * x) ^ 2 := by
    have h1 : (1 - x) / (1 + x) = (1 - x ^ 2) / (1 + x) ^ 2 := by
      field_simp [h1x_pos.ne']
      ring
    rw [h1]
    exact div_le_div_of_nonneg_left (by nlinarith) (pow_pos hden 2) hden_le
  have hmul : (1 - b ^ 2) * (p / 2) * ((1 - x) / (1 + x)) ≤ (p / 2) * (1 - u ^ 2) := by
    rw [h1u2]
    have hnn : 0 ≤ (1 - b ^ 2) * (p / 2) := mul_nonneg (by nlinarith) (by linarith)
    calc (1 - b ^ 2) * (p / 2) * ((1 - x) / (1 + x))
        ≤ (1 - b ^ 2) * (p / 2) * ((1 - x ^ 2) / (1 + b * x) ^ 2) :=
          mul_le_mul_of_nonneg_left hfrac hnn
      _ = (p / 2) * ((1 - b ^ 2) * (1 - x ^ 2) / (1 + b * x) ^ 2) := by ring
  linarith

end UpstreamLemmas

section VectorTaylorBounds

variable {t : ℝ≥0∞} [Fact (1 ≤ t)] {n : ℕ}

/-- Homogeneous Fréchet Taylor expansion `(2.1)` (`Eq-BS-1.6`): every holomorphic mapping
`f : B_X → Y` into a complex Banach space `Y` satisfies
`f z = ∑' s, Complex.taylorHomogPoly f s z` for all `z ∈ B_X`. -/
theorem hasSum_taylorHomogPoly {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {f : X → Y} (hf : DifferentiableOn ℂ f (ball 0 1)) {z : X} (hz : z ∈ ball 0 1) :
    HasSum (fun s : ℕ ↦ Complex.taylorHomogPoly f s z) (f z) := by
  simpa only [Complex.taylorHomogPoly_apply] using hf.hasSum_iteratedFDeriv_ball hz

/-- Coordinate-wise slice identity: for holomorphic `f : X → (Fin n → ℂ)` on `ball 0 1`, any
direction `w : X`, and `j : Fin n`, the `j`-th coordinate of `Complex.taylorHomogPoly f s w` is
the `s`-th Maclaurin coefficient of the scalar slice `ζ ↦ f (ζ • w) j`. -/
theorem taylorHomogPoly_apply_coord_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : X → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f (ball 0 1))
    (w : X) (s : ℕ) (j : Fin n) :
    Complex.taylorHomogPoly f s w j =
      Complex.taylorCoeffAtZero (fun ζ : ℂ ↦ f (ζ • w) j) s := by
  let projJ : (Fin n → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j
  have hproj : DifferentiableOn ℂ (fun x : X ↦ f x j) (ball 0 1) :=
    projJ.differentiable.comp_differentiableOn hf
  have hslice := hproj.iteratedDeriv_comp_smul_eq_iteratedFDeriv isOpen_ball
    (mem_ball_self zero_lt_one) w s
  simp only [zero_add] at hslice
  have hcf : ContDiffOn ℂ (⊤ : ℕ∞) f (ball 0 1) :=
    hf.contDiffOn_of_completeSpace isOpen_ball
  have hca : ContDiffAt ℂ (⊤ : ℕ∞) f 0 :=
    hcf.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left projJ hca (i := s) (by simp)
  have hval : iteratedFDeriv ℂ s (fun x : X ↦ f x j) 0 (fun _ ↦ w) =
      (iteratedFDeriv ℂ s f 0 (fun _ ↦ w)) j := by
    have hcomp' := congrArg (fun M ↦ M (fun _ ↦ w)) hcomp
    simpa [projJ, Function.comp_def] using hcomp'
  rw [Complex.taylorHomogPoly_apply, Pi.smul_apply, smul_eq_mul, Complex.taylorCoeffAtZero_def,
    hslice, hval]

/-- Wiener vector coefficient bound `(4.1)` (`Eq-BS-1.12`, line 696): for `f ∈ ℋ(B_{ℓ_t^n}, D̄^n)`
satisfying `IsBalancedConstantTerm f`, every `z ∈ B_{ℓ_t^n}` and every `s ≥ 1` satisfy
`‖Complex.taylorHomogPoly f s z‖ ≤ (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ s`. -/
theorem norm_taylorHomogPoly_le_one_sub_sq
    {f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)}
    (hf : IsBoundedHolomorphic f) (hbal : IsBalancedConstantTerm f)
    {z : PiLp t (fun _ : Fin n ↦ ℂ)} (hz : z ∈ ball 0 1) {s : ℕ} (hs : 1 ≤ s) :
    ‖Complex.taylorHomogPoly f s z‖ ≤ (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ s := by
  have hb0 : 0 ≤ 1 - ‖f 0‖ ^ 2 := by
    have := hf.norm_zero_le_one
    nlinarith [norm_nonneg (f 0)]
  by_cases hz0 : z = 0
  · subst hz0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hs)
    have h0 : Complex.taylorHomogPoly f (m + 1) 0 = 0 := by
      rw [Complex.taylorHomogPoly_apply]
      have hmap : (iteratedFDeriv ℂ (m + 1) f 0) (fun _ : Fin (m + 1) ↦ (0 : PiLp t _)) = 0 :=
        (iteratedFDeriv ℂ (m + 1) f 0).map_coord_zero (0 : Fin (m + 1)) rfl
      rw [hmap, smul_zero]
    rw [h0, norm_zero, norm_zero, zero_pow (Nat.succ_ne_zero m), mul_zero]
  · set r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz0
    set z₀ : PiLp t (fun _ : Fin n ↦ ℂ) := (r : ℂ)⁻¹ • z
    have hz₀_norm : ‖z₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        inv_mul_cancel₀ hr_pos.ne']
    have hz_eq : z = (r : ℂ) • z₀ := by
      dsimp only [z₀]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_smul]
    have hhom : ‖Complex.taylorHomogPoly f s z‖ = r ^ s * ‖Complex.taylorHomogPoly f s z₀‖ := by
      conv_lhs => rw [hz_eq]
      rw [Complex.taylorHomogPoly_smul, norm_smul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]
    rw [hhom, mul_comm (1 - ‖f 0‖ ^ 2) (r ^ s)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr_pos.le s)
    rw [pi_norm_le_iff_of_nonneg hb0]
    intro j
    rw [taylorHomogPoly_apply_coord_eq hf.differentiableOn z₀ s j]
    let g : ℂ → ℂ := fun ζ ↦ f (ζ • z₀) j
    have hg_maps_ball : MapsTo (fun ζ : ℂ ↦ ζ • z₀) (ball (0 : ℂ) 1) (ball 0 1) := by
      intro ζ hζ
      rw [mem_ball_zero_iff, norm_smul, hz₀_norm, mul_one]
      exact mem_ball_zero_iff.mp hζ
    let projJ : (Fin n → ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
      projJ.differentiable.comp_differentiableOn
        (hf.differentiableOn.comp (differentiable_id.smul_const z₀).differentiableOn hg_maps_ball)
    have hg_maps : MapsTo g (ball 0 1) (closedBall 0 1) := fun ζ hζ ↦ by
      rw [mem_closedBall_zero_iff]
      exact (norm_le_pi_norm (f (ζ • z₀)) j).trans (hf.norm_le_one (hg_maps_ball hζ))
    have hwiener := Complex.IsBoundedByOneOnDisc.norm_taylorCoeffAtZero_le
      (f := g) ⟨hg_diff, hg_maps⟩ hs
    have hg0 : ‖g 0‖ = ‖f 0‖ := by
      simpa [g] using (isBalancedConstantTerm_iff.mp hbal) j
    rwa [hg0] at hwiener

/-- Summability of the homogeneous Taylor norm series on `B_{ℓ_t^n}`. -/
theorem summable_norm_taylorHomogPoly
    {f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)}
    (hf : IsBoundedHolomorphic f) (hbal : IsBalancedConstantTerm f)
    {z : PiLp t (fun _ : Fin n ↦ ℂ)} (hz : z ∈ ball 0 1) :
    Summable fun s : ℕ ↦ ‖Complex.taylorHomogPoly f s z‖ := by
  rw [← summable_nat_add_iff 1]
  have hr : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hgeom : Summable fun s : ℕ ↦ (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ (s + 1) := by
    have := (summable_geometric_of_lt_one (norm_nonneg z) hr).mul_left
      ((1 - ‖f 0‖ ^ 2) * ‖z‖)
    exact this.congr fun s ↦ by rw [pow_succ']; ring
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun s ↦ norm_taylorHomogPoly_le_one_sub_sq hf hbal hz (Nat.succ_pos s)) hgeom

/-- Summability of the lacunary homogeneous Taylor norm series `s ↦ ‖P_{qs+m}(z)‖` on
`B_{ℓ_t^n}`. -/
theorem summable_norm_taylorHomogPoly_lacunary
    {f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)}
    (hf : IsBoundedHolomorphic f) (hbal : IsBalancedConstantTerm f)
    {z : PiLp t (fun _ : Fin n ↦ ℂ)} (hz : z ∈ ball 0 1) (m : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    Summable fun s : ℕ ↦ ‖Complex.taylorHomogPoly f (q * (s + 1) + m) z‖ := by
  have hr : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hrq : ‖z‖ ^ q < 1 := pow_lt_one₀ (norm_nonneg z) hr (Nat.one_le_iff_ne_zero.mp hq)
  have hgeom : Summable fun s : ℕ ↦ (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ (q * (s + 1) + m) := by
    have := (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg z) q) hrq).mul_left
      ((1 - ‖f 0‖ ^ 2) * ‖z‖ ^ (q + m))
    refine this.congr fun s ↦ ?_
    rw [← pow_mul, mul_add, mul_one, add_assoc, add_comm q m, ← add_assoc, pow_add, pow_add]
    ring
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hgeom
  have hpos : 1 ≤ q * (s + 1) + m := by nlinarith
  exact norm_taylorHomogPoly_le_one_sub_sq hf hbal hz hpos

/-- Summability of the squared homogeneous Taylor norm series on `B_{ℓ_t^n}`. -/
theorem summable_norm_taylorHomogPoly_sq
    {f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)}
    (hf : IsBoundedHolomorphic f) (hbal : IsBalancedConstantTerm f)
    {z : PiLp t (fun _ : Fin n ↦ ℂ)} (hz : z ∈ ball 0 1) :
    Summable fun s : ℕ ↦ ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2 := by
  have h1 := (summable_nat_add_iff 1).mpr (summable_norm_taylorHomogPoly hf hbal hz)
  have hb : ∀ s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ ≤ 1 := fun s ↦ by
    have hle := norm_taylorHomogPoly_le_one_sub_sq hf hbal hz (Nat.succ_pos s)
    have hr1 : ‖z‖ ^ (s + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    have h0 : 1 - ‖f 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f 0)]
    exact hle.trans ((mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) (s + 1)) h0).trans hr1)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun s ↦ ?_) h1
  rw [sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb s)

/-- Summability of the area-weighted homogeneous Taylor series `S_z` on `B_{ℓ_t^n}`. -/
theorem summable_mul_norm_taylorHomogPoly_sq
    {f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)}
    (hf : IsBoundedHolomorphic f) (hbal : IsBalancedConstantTerm f)
    {z : PiLp t (fun _ : Fin n ↦ ℂ)} (hz : z ∈ ball 0 1) :
    Summable fun s : ℕ ↦ ((s + 1 : ℕ) : ℝ) * ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2 := by
  set q : ℝ := ‖z‖ ^ 2
  have hr : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq0]
    exact pow_lt_one₀ (norm_nonneg z) hr two_ne_zero
  have hdom0 : Summable fun s : ℕ ↦ (s : ℝ) * q ^ s :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hq1).congr fun s ↦ by rw [pow_one]
  have hdom : Summable fun s : ℕ ↦ ((s + 1 : ℕ) : ℝ) * q ^ (s + 1) :=
    (summable_nat_add_iff 1).mpr hdom0
  have h1 : ∀ s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2 ≤ q ^ (s + 1) := fun s ↦ by
    have hle := norm_taylorHomogPoly_le_one_sub_sq hf hbal hz (Nat.succ_pos s)
    have h0 : 1 - ‖f 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f 0)]
    have hle' : ‖Complex.taylorHomogPoly f (s + 1) z‖ ≤ ‖z‖ ^ (s + 1) :=
      hle.trans (mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) _) h0)
    calc ‖Complex.taylorHomogPoly f (s + 1) z‖ ^ 2
        ≤ (‖z‖ ^ (s + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle' 2
      _ = q ^ (s + 1) := by dsimp only [q]; rw [← pow_mul, mul_comm, pow_mul]
  refine Summable.of_nonneg_of_le (fun s ↦ by positivity) (fun s ↦ ?_) hdom
  exact mul_le_mul_of_nonneg_left (h1 s) (Nat.cast_nonneg _)

/-- Difference bound `(4.2)` (`Eq-4.3`, line 701): for `f ∈ ℋ(B_{ℓ_t^n}, D̄^n)` with
`IsBalancedConstantTerm f` and a Schwarz mapping `v` with zero of order `m₂ ≥ 1` at `0`,
`‖f (v z) - f 0‖ ≤ (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ m₂ / (1 - ‖z‖ ^ m₂)` for all `z ∈ B_{ℓ_t^n}`. -/
theorem norm_comp_sub_zero_le
    {f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)}
    (hf : IsBoundedHolomorphic f) (hbal : IsBalancedConstantTerm f)
    {v : PiLp t (fun _ : Fin n ↦ ℂ) → PiLp t (fun _ : Fin n ↦ ℂ)} {m₂ : ℕ} (hm₂ : 1 ≤ m₂)
    (hv : Complex.IsBanachSchwarzMap v) (hord : Complex.HasZeroOrderAt v m₂)
    {z : PiLp t (fun _ : Fin n ↦ ℂ)} (hz : z ∈ ball 0 1) :
    ‖f (v z) - f 0‖ ≤ (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ m₂ / (1 - ‖z‖ ^ m₂) := by
  have hvz : v z ∈ ball 0 1 := hv.mapsTo hz
  have hsum := hasSum_taylorHomogPoly hf.differentiableOn hvz
  have hsum_sub : HasSum (fun s : ℕ ↦ Complex.taylorHomogPoly f (s + 1) (v z)) (f (v z) - f 0) := by
    have h0 : Complex.taylorHomogPoly f 0 (v z) = f 0 := by
      simp [Complex.taylorHomogPoly_apply, iteratedFDeriv_zero_apply]
    have h' := (hasSum_nat_add_iff' 1).mpr hsum
    simpa [Finset.sum_range_one, h0] using h'
  have hnorm_sum := (summable_nat_add_iff 1).mpr (summable_norm_taylorHomogPoly hf hbal hvz)
  have htri : ‖f (v z) - f 0‖ ≤ ∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) (v z)‖ := by
    rw [← hsum_sub.tsum_eq]
    exact norm_tsum_le_tsum_norm hnorm_sum
  have hv_le : ‖v z‖ ≤ ‖z‖ ^ m₂ := schwarz_order_bound hv hord hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzm_lt : ‖z‖ ^ m₂ < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (Nat.one_le_iff_ne_zero.mp hm₂)
  have hb0 : 0 ≤ 1 - ‖f 0‖ ^ 2 := by nlinarith [hf.norm_zero_le_one, norm_nonneg (f 0)]
  have hgeom : Summable fun s : ℕ ↦ (1 - ‖f 0‖ ^ 2) * (‖z‖ ^ m₂) ^ (s + 1) := by
    have := (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg z) m₂) hzm_lt).mul_left
      ((1 - ‖f 0‖ ^ 2) * ‖z‖ ^ m₂)
    exact this.congr fun s ↦ by rw [pow_succ']; ring
  have hle_sum : (∑' s : ℕ, ‖Complex.taylorHomogPoly f (s + 1) (v z)‖) ≤
      ∑' s : ℕ, (1 - ‖f 0‖ ^ 2) * (‖z‖ ^ m₂) ^ (s + 1) := by
    refine hnorm_sum.tsum_le_tsum (fun s ↦ ?_) hgeom
    exact (norm_taylorHomogPoly_le_one_sub_sq hf hbal hvz (Nat.succ_pos s)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_le (s + 1)) hb0)
  have heval : (∑' s : ℕ, (1 - ‖f 0‖ ^ 2) * (‖z‖ ^ m₂) ^ (s + 1)) =
      (1 - ‖f 0‖ ^ 2) * ‖z‖ ^ m₂ / (1 - ‖z‖ ^ m₂) := by
    rw [show (fun s : ℕ ↦ (1 - ‖f 0‖ ^ 2) * (‖z‖ ^ m₂) ^ (s + 1)) =
        fun s : ℕ ↦ ((1 - ‖f 0‖ ^ 2) * ‖z‖ ^ m₂) * (‖z‖ ^ m₂) ^ s from funext fun s ↦ by
          rw [pow_succ']; ring,
      tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg (norm_nonneg z) m₂) hzm_lt,
      div_eq_mul_inv]
  exact (htri.trans hle_sum).trans_eq heval

end VectorTaylorBounds

section WitnessBuilders

/-- Coordinate-0 embedding `c ↦ (c, 0, …, 0)` into `PiLp t (fun _ : Fin n ↦ ℂ)`. -/
def coordSingle (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) (c : ℂ) :
    PiLp t (fun _ : Fin n ↦ ℂ) :=
  WithLp.toLp t (Pi.single ⟨0, hn⟩ c)

/-- Definitional expansion of `coordSingle`. -/
theorem coordSingle_def (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) (c : ℂ) :
    coordSingle n hn t c = WithLp.toLp t (Pi.single ⟨0, hn⟩ c) := by
  unfold coordSingle; rfl

/-- The `0`-th coordinate of `coordSingle n hn t c` is `c`. -/
@[simp]
theorem coordSingle_apply_zero (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) (c : ℂ) :
    coordSingle n hn t c ⟨0, hn⟩ = c := by
  simp [coordSingle_def]

/-- Norm of `coordSingle n hn t c` equals `‖c‖` for every `1 ≤ t ≤ ∞`. -/
@[simp]
theorem norm_coordSingle (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)] (c : ℂ) :
    ‖coordSingle n hn t c‖ = ‖c‖ := by
  rw [coordSingle_def, PiLp.toLp_single, PiLp.norm_single]

/-- Continuous linear map `c ↦ coordSingle n hn t c`. -/
noncomputable def coordSingleCLM (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)] :
    ℂ →L[ℂ] PiLp t (fun _ : Fin n ↦ ℂ) :=
  LinearMap.mkContinuous
    { toFun := coordSingle n hn t
      map_add' := fun x y ↦ by
        ext j
        simp [coordSingle_def, Pi.single_add]
      map_smul' := fun a x ↦ by
        ext j
        simp [coordSingle_def] }
    1 (fun c ↦ by simp [norm_coordSingle])

@[simp]
theorem coordSingleCLM_apply (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)] (c : ℂ) :
    coordSingleCLM n hn t c = coordSingle n hn t c := by
  unfold coordSingleCLM; rfl

/-- Continuous linear coordinate-0 projection `z ↦ z 0` on `PiLp t (fun _ : Fin n ↦ ℂ)`. -/
noncomputable def coordProj0CLM (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)] :
    PiLp t (fun _ : Fin n ↦ ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z ⟨0, hn⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun z ↦ by
      rw [one_mul]
      exact PiLp.norm_apply_le z ⟨0, hn⟩)

@[simp]
theorem coordProj0CLM_apply (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)]
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) :
    coordProj0CLM n hn t z = z ⟨0, hn⟩ := by
  unfold coordProj0CLM; rfl

/-- Coordinate-0 power Schwarz mapping `z ↦ (σ * z_0^m, 0, …, 0)` on `PiLp t (Fin n → ℂ)`. -/
def coordPowSchwarz (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) (m : ℕ) (σ : ℂ)
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) : PiLp t (fun _ : Fin n ↦ ℂ) :=
  coordSingle n hn t (σ * (z ⟨0, hn⟩) ^ m)

/-- Definitional expansion of `coordPowSchwarz`. -/
theorem coordPowSchwarz_def (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) (m : ℕ) (σ : ℂ)
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) :
    coordPowSchwarz n hn t m σ z = coordSingle n hn t (σ * (z ⟨0, hn⟩) ^ m) := by
  unfold coordPowSchwarz; rfl

/-- For `1 ≤ m` and `‖σ‖ = 1`, `coordPowSchwarz n hn t m σ` is a Banach Schwarz mapping. -/
theorem isBanachSchwarzMap_coordPowSchwarz (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)]
    {m : ℕ} (hm : 1 ≤ m) {σ : ℂ} (hσ : ‖σ‖ = 1) :
    Complex.IsBanachSchwarzMap (coordPowSchwarz n hn t m σ) := by
  rw [Complex.isBanachSchwarzMap_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hdiff : Differentiable ℂ (coordPowSchwarz n hn t m σ) := by
      have h1 : Differentiable ℂ (fun z : PiLp t (fun _ : Fin n ↦ ℂ) ↦
          σ * (coordProj0CLM n hn t z) ^ m) :=
        ((coordProj0CLM n hn t).differentiable.pow m).const_mul σ
      exact (coordSingleCLM n hn t).differentiable.comp h1
    exact hdiff.differentiableOn
  · intro z hz
    rw [mem_ball_zero_iff, coordPowSchwarz_def, norm_coordSingle, norm_mul, hσ, one_mul, norm_pow]
    have hz0 : ‖z ⟨0, hn⟩‖ < 1 :=
      (PiLp.norm_apply_le z ⟨0, hn⟩).trans_lt (mem_ball_zero_iff.mp hz)
    exact pow_lt_one₀ (norm_nonneg _) hz0 (Nat.one_le_iff_ne_zero.mp hm)
  · simp [coordPowSchwarz_def, zero_pow (Nat.one_le_iff_ne_zero.mp hm), coordSingle_def]

/-- For `1 ≤ m` and `‖σ‖ = 1`, `coordPowSchwarz n hn t m σ` has a zero of exact order `m` at `0`. -/
theorem hasZeroOrderAt_coordPowSchwarz (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)]
    {m : ℕ} (hm : 1 ≤ m) {σ : ℂ} (hσ : ‖σ‖ = 1) :
    Complex.HasZeroOrderAt (coordPowSchwarz n hn t m σ) m := by
  rw [Complex.hasZeroOrderAt_iff]
  let g : ℂ → ℂ := fun ζ ↦ σ * ζ ^ m
  have hg_cd : ContDiff ℂ (⊤ : ℕ∞) g :=
    contDiff_const.mul (contDiff_id.pow m)
  have hcomp_eq : coordPowSchwarz n hn t m σ =
      (coordSingleCLM n hn t) ∘ (g ∘ (coordProj0CLM n hn t)) := by
    funext z; rfl
  have hiter : ∀ k : ℕ, iteratedFDeriv ℂ k (coordPowSchwarz n hn t m σ) 0 =
      (coordSingleCLM n hn t).compContinuousMultilinearMap
        ((iteratedFDeriv ℂ k g 0).compContinuousLinearMap fun _ ↦ coordProj0CLM n hn t) := by
    intro k
    rw [hcomp_eq]
    have hcomp_cd : ContDiffAt ℂ (⊤ : ℕ∞) (g ∘ coordProj0CLM n hn t) 0 :=
      (hg_cd.comp (coordProj0CLM n hn t).contDiff).contDiffAt
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left (coordSingleCLM n hn t) hcomp_cd (by simp)]
    congr 1
    exact ContinuousLinearMap.iteratedFDeriv_comp_right (coordProj0CLM n hn t) hg_cd 0 (by simp)
  have hderiv_g : ∀ k : ℕ, iteratedDeriv k g 0 = if k = m then σ * (m.factorial : ℂ) else 0 := by
    intro k
    have hpow : iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ m) 0 =
        if k = m then (m.factorial : ℂ) else 0 := by
      have h1 : iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ m) (0 : ℂ) =
          (m.descFactorial k : ℂ) * (0 : ℂ) ^ (m - k) := iteratedDeriv_pow m k
      by_cases hkm : k = m
      · subst hkm
        simp [h1, Nat.descFactorial_self]
      · by_cases hlt : k < m
        · simp [h1, hkm, zero_pow (Nat.sub_ne_zero_of_lt hlt)]
        · have hgt : m < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hkm)
          simp [h1, hkm, Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
    have hsmul : iteratedDeriv k (σ • (fun ζ : ℂ ↦ ζ ^ m)) 0 =
        σ • iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ m) 0 :=
      iteratedDeriv_const_smul_field σ (fun ζ : ℂ ↦ ζ ^ m)
    have hgeq : g = σ • (fun ζ : ℂ ↦ ζ ^ m) := funext fun _ ↦ rfl
    rw [hgeq, hsmul, hpow]
    split_ifs <;> simp [smul_eq_mul]
  constructor
  · intro k hk
    rw [hiter k]
    ext v i
    have hmult : iteratedFDeriv ℂ k g 0 (fun j ↦ coordProj0CLM n hn t (v j)) = 0 := by
      have h1 : iteratedFDeriv ℂ k g 0 (fun j ↦ coordProj0CLM n hn t (v j)) =
          (∏ j : Fin k, coordProj0CLM n hn t (v j)) • iteratedFDeriv ℂ k g 0 (fun _ ↦ (1 : ℂ)) := by
        simpa [smul_eq_mul] using
          (iteratedFDeriv ℂ k g 0).map_smul_univ (fun j ↦ coordProj0CLM n hn t (v j))
            (fun _ ↦ (1 : ℂ))
      rw [h1, ← iteratedDeriv_eq_iteratedFDeriv, hderiv_g k, ite_eq_right_iff.mpr (fun h ↦
        absurd h hk.ne), smul_zero]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_apply,
      coordSingleCLM_apply, hmult, zero_apply]
    simp [coordSingle_def]
  · intro hzero
    have heval := congrArg (fun M ↦ (M (fun _ : Fin m ↦ coordSingle n hn t 1)) ⟨0, hn⟩) hzero
    rw [hiter m] at heval
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_apply,
      coordProj0CLM_apply, coordSingle_apply_zero, zero_apply, coordSingleCLM_apply] at heval
    rw [← iteratedDeriv_eq_iteratedFDeriv, hderiv_g m, ite_eq_left_iff.mpr (fun h ↦
      absurd rfl h)] at heval
    have hσ_ne : σ ≠ 0 := fun h0 ↦ by simp [h0] at hσ
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    exact mul_ne_zero hσ_ne hfac_ne heval

/-- Lift a family of 1D functions `g : Fin n → ℂ → ℂ` to `PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ)`
via the `0`-th coordinate `z ↦ (j ↦ g j (z 0))`. -/
def oneDimLift (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) (g : Fin n → ℂ → ℂ)
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) : Fin n → ℂ :=
  fun j ↦ g j (z ⟨0, hn⟩)

/-- Definitional expansion of `oneDimLift`. -/
theorem oneDimLift_def (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) (g : Fin n → ℂ → ℂ)
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) :
    oneDimLift n hn t g z = fun j ↦ g j (z ⟨0, hn⟩) := by
  unfold oneDimLift; rfl

@[simp]
theorem oneDimLift_apply (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) (g : Fin n → ℂ → ℂ)
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) (j : Fin n) :
    oneDimLift n hn t g z j = g j (z ⟨0, hn⟩) := by
  unfold oneDimLift; rfl

/-- If each `g j` belongs to `Complex.IsBoundedByOneOnDisc`, then `oneDimLift n hn t g` belongs
to `IsBoundedHolomorphic`. -/
theorem isBoundedHolomorphic_oneDimLift (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)]
    {g : Fin n → ℂ → ℂ} (hg : ∀ j : Fin n, Complex.IsBoundedByOneOnDisc (g j)) :
    IsBoundedHolomorphic (oneDimLift n hn t g) := by
  rw [isBoundedHolomorphic_iff]
  have hproj_maps : MapsTo (coordProj0CLM n hn t) (ball 0 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, coordProj0CLM_apply]
    exact (PiLp.norm_apply_le z ⟨0, hn⟩).trans_lt (mem_ball_zero_iff.mp hz)
  refine ⟨?_, ?_⟩
  · rw [differentiableOn_pi]
    intro j
    exact (hg j).1.comp (coordProj0CLM n hn t).differentiable.differentiableOn hproj_maps
  · intro z hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    exact (hg j).norm_le_one (hproj_maps hz)

/-- Exact Fréchet Taylor term formula for `oneDimLift`: for every `s : ℕ`, `z ∈ ball 0 1`, and
`j : Fin n`, `(Complex.taylorHomogPoly (oneDimLift n hn t g) s z) j` equals
`Complex.taylorCoeffAtZero (g j) s * (z 0) ^ s`. -/
theorem taylorHomogPoly_oneDimLift (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)]
    {g : Fin n → ℂ → ℂ} (hg : ∀ j : Fin n, DifferentiableOn ℂ (g j) (ball 0 1))
    (z : PiLp t (fun _ : Fin n ↦ ℂ)) (hz : z ∈ ball 0 1) (s : ℕ) (j : Fin n) :
    Complex.taylorHomogPoly (oneDimLift n hn t g) s z j =
      Complex.taylorCoeffAtZero (g j) s * (z ⟨0, hn⟩) ^ s := by
  have hproj_maps : MapsTo (coordProj0CLM n hn t) (ball 0 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, coordProj0CLM_apply]
    exact (PiLp.norm_apply_le w ⟨0, hn⟩).trans_lt (mem_ball_zero_iff.mp hw)
  have hdiff : DifferentiableOn ℂ (oneDimLift n hn t g) (ball 0 1) := by
    rw [differentiableOn_pi]
    intro i
    exact (hg i).comp (coordProj0CLM n hn t).differentiable.differentiableOn hproj_maps
  rw [taylorHomogPoly_apply_coord_eq hdiff z s j]
  have hslice_eq : (fun ζ : ℂ ↦ oneDimLift n hn t g (ζ • z) j) =
      fun ζ : ℂ ↦ g j (z ⟨0, hn⟩ * ζ) := by
    funext ζ
    simp [oneDimLift_apply, smul_eq_mul, mul_comm]
  rw [hslice_eq, Complex.taylorCoeffAtZero_comp_mul (hg j)
      ((PiLp.norm_apply_le z ⟨0, hn⟩).trans (mem_ball_zero_iff.mp hz).le) s, mul_comm]

/-- Non-vacuity of the standing hypotheses of Sections 2–3: for every `n ≥ 1`, every `1 ≤ t ≤ ∞`,
and every `m₁, m₂ ≥ 1`, there exist a non-constant `f ∈ ℋ(B_{ℓ_t^n}, D̄^n)` satisfying
`IsBalancedConstantTerm f` and Schwarz mappings `v₁, v₂` of exact orders `m₁, m₂` at `0`. -/
theorem standing_hypotheses_nonvacuous (n : ℕ) (hn : 1 ≤ n) (t : ℝ≥0∞) [Fact (1 ≤ t)]
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ∃ (f : PiLp t (fun _ : Fin n ↦ ℂ) → (Fin n → ℂ))
      (v₁ v₂ : PiLp t (fun _ : Fin n ↦ ℂ) → PiLp t (fun _ : Fin n ↦ ℂ)),
      IsBoundedHolomorphic f ∧ IsBalancedConstantTerm f ∧
      f (coordSingle n hn t (1 / 2)) ≠ f 0 ∧
      Complex.IsBanachSchwarzMap v₁ ∧ Complex.HasZeroOrderAt v₁ m₁ ∧
      Complex.IsBanachSchwarzMap v₂ ∧ Complex.HasZeroOrderAt v₂ m₂ := by
  let f := oneDimLift n hn t (fun _ ↦ Complex.bohrExtremal (1 / 2))
  let v₁ := coordPowSchwarz n hn t m₁ 1
  let v₂ := coordPowSchwarz n hn t m₂ (-1)
  have h12 : |(1 / 2 : ℝ)| < 1 := by norm_num
  refine ⟨f, v₁, v₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isBoundedHolomorphic_oneDimLift n hn t fun _ ↦
      (Complex.isUnitDiscSelfMap_bohrExtremal h12).isBoundedByOneOnDisc
  · rw [isBalancedConstantTerm_iff]
    intro j
    have h0 : f 0 = fun _ : Fin n ↦ ((1 / 2 : ℝ) : ℂ) := by
      ext i; simp [f, oneDimLift_apply, Complex.bohrExtremal_apply]
    rw [h0]
    have hnorm : ‖(fun _ : Fin n ↦ ((1 / 2 : ℝ) : ℂ))‖ = ‖((1 / 2 : ℝ) : ℂ)‖ := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro _; exact le_rfl
      · exact norm_le_pi_norm (fun _ : Fin n ↦ ((1 / 2 : ℝ) : ℂ)) ⟨0, hn⟩
    exact hnorm.symm
  · intro heq
    have h0 := congrFun heq ⟨0, hn⟩
    simp [f, oneDimLift_apply, Complex.bohrExtremal_apply] at h0
  · exact isBanachSchwarzMap_coordPowSchwarz n hn t hm₁ norm_one
  · exact hasZeroOrderAt_coordPowSchwarz n hn t hm₁ norm_one
  · exact isBanachSchwarzMap_coordPowSchwarz n hn t hm₂ (by simp)
  · exact hasZeroOrderAt_coordPowSchwarz n hn t hm₂ (by simp)

end WitnessBuilders

end Papers.arxiv_2509_03532
