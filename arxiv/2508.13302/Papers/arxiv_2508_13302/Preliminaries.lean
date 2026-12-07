module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chee-Khian Sim, "A First Order Algorithm on
   an Optimization Problem with Improved Convergence when Problem is Convex", arXiv:2508.13302,
   https://arxiv.org/abs/2508.13302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_13302.Defs

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Technical Preliminaries for Algorithm mFISTA

Formalizes Subsection 1.1, Section 2 properties of the lower curvature modulus `\underline{m}`
and adaptive estimates `L_k`, Proposition 2.2 on Nesterov weights `a_k`, and Section 3
technical bounds (Propositions 3.1, 3.2, and 3.3) from
Chee-Khian Sim, *A First Order Algorithm on an Optimization Problem with Improved Convergence
when Problem is Convex* (`arXiv:2508.13302v1`).

## Main declarations

* `Papers.arxiv_2508_13302.norm_metricProj_sub_le`,
  `Papers.arxiv_2508_13302.norm_sub_sq_triangle`: projection nonexpansiveness and three-point
  norm identity.
* `Papers.arxiv_2508_13302.abs_sub_linearization_le`,
  `Papers.arxiv_2508_13302.lowerCurvatureModulus_nonneg`,
  `Papers.arxiv_2508_13302.lowerCurvatureModulus_le`,
  `Papers.arxiv_2508_13302.lowerCurvatureModulus_spec`,
  `Papers.arxiv_2508_13302.lowerCurvatureModulus_eq_zero_iff_convexOn`: quadratic descent bounds
  and characterization of the minimal lower curvature modulus `\underline{m}`.
* `Papers.arxiv_2508_13302.IsMFISTASeq.v_sub_grad_mem_subdifferential`,
  `Papers.arxiv_2508_13302.IsMFISTASeq.Lseq_nonneg`,
  `Papers.arxiv_2508_13302.IsMFISTASeq.Lseq_le_lowerCurvatureModulus`,
  `Papers.arxiv_2508_13302.IsMFISTASeq.Lseq_eq_zero_of_convexOn`: subdifferential inclusion and
  convexity detection bounds `0 ≤ L_k ≤ \underline{m} ≤ L`.
* `Papers.arxiv_2508_13302.nesterovWeight_ge_quarter_add_one`,
  `Papers.arxiv_2508_13302.nesterovWeight_le_one_add`,
  `Papers.arxiv_2508_13302.tendsto_nesterovWeight_ratio`: Proposition 2.2 on `a_k`.
* `Papers.arxiv_2508_13302.upper_lower_bound_fk`,
  `Papers.arxiv_2508_13302.convexity_fk_bound`,
  `Papers.arxiv_2508_13302.technical_momentum_bound`: Propositions 3.1, 3.2, and 3.3.

## Source correspondence

Read against `NonconvexFISTA_Ver6.tex`:

* Eq. (1) (line 212), Eq. (2) (line 220):
  `norm_metricProj_sub_le`, `norm_sub_sq_triangle`.
* Eq. (4) (line 250), Eq. (7) (line 285):
  `abs_sub_linearization_le`, `lowerCurvatureModulus_nonneg`, `lowerCurvatureModulus_le`,
  `lowerCurvatureModulus_spec`, `lowerCurvatureModulus_eq_zero_iff_convexOn`.
* Remark 2.1 (line 423): `IsMFISTASeq.Lseq_nonneg`, `IsMFISTASeq.Lseq_le_lowerCurvatureModulus`,
  `IsMFISTASeq.Lseq_le`, `IsMFISTASeq.Lseq_eq_zero_of_convexOn`.
* Proposition 2.2 (line 428), Eq. (14)–(15) (lines 430–436):
  `nesterovWeight_ge_quarter_add_one`, `nesterovWeight_le_one_add`,
  `nesterovWeight_ratio_mem_Icc`, `tendsto_nesterovWeight_ratio`.
* Proposition 3.1 (line 477): `upper_lower_bound_fk`.
* Proposition 3.2 (line 537), Eq. (18) (line 539): `convexity_fk_bound`.
* Proposition 3.3 (line 583), Eq. (19) (line 585): `technical_momentum_bound`.

## Formalization notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_13302

section GeometryAndAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three-point inner-product norm identity
`‖a - b‖ ^ 2 - 2 * ⟪a - b, a - c⟫ + ‖a - c‖ ^ 2 = ‖b - c‖ ^ 2`. -/
theorem norm_sub_sq_triangle (a b c : H) :
    ‖a - b‖ ^ 2 - 2 * ⟪a - b, a - c⟫ + ‖a - c‖ ^ 2 = ‖b - c‖ ^ 2 := by
  have hbc : b - c = (a - c) - (a - b) := by abel
  rw [hbc, norm_sub_sq_real (a - c) (a - b), real_inner_comm (a - c) (a - b)]
  ring

/-- Nonexpansiveness of the Euclidean/Hilbert metric projection onto a closed convex set `Ω`
relative to any point `y ∈ Ω`. -/
theorem norm_metricProj_sub_le [CompleteSpace H] {Ω : Set H} (x : H) {y : H} (hy : y ∈ Ω) :
    ‖Optimization.metricProj Ω x - y‖ ≤ ‖x - y‖ := by
  have hlip := Optimization.lipschitzWith_one_metricProj Ω x y
  rw [Optimization.metricProj_eq_self hy] at hlip
  simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm] at hlip
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 hlip

end GeometryAndAlgebra

section SmoothnessAndCurvature

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasDerivAt_seg (u₂ u₁ : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) • u₂ + s • u₁) (u₁ - u₂) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  have h2 := (h1.smul_const u₂).add ((hasDerivAt_id' t).smul_const u₁)
  convert h2 using 1
  module

variable [CompleteSpace H]

/-- Upper quadratic descent bound `f u₁ - linearization f u₁ u₂ ≤ (L / 2) * ‖u₁ - u₂‖ ^ 2`
for `u₁, u₂ ∈ Ω` when `Ω` is convex, `f` is Fréchet differentiable on `Ω`, and `gradient f` is
`L`-Lipschitz on `Ω`. -/
theorem sub_linearization_le {f : H → ℝ} {Ω : Set H} {L : ℝ}
    (hΩ : Convex ℝ Ω) (hf : ∀ u ∈ Ω, DifferentiableAt ℝ f u)
    (hlip : ∀ u₁ ∈ Ω, ∀ u₂ ∈ Ω, ‖gradient f u₁ - gradient f u₂‖ ≤ L * ‖u₁ - u₂‖)
    {u₁ u₂ : H} (hu₁ : u₁ ∈ Ω) (hu₂ : u₂ ∈ Ω) :
    f u₁ - linearization f u₁ u₂ ≤ (L / 2) * ‖u₁ - u₂‖ ^ 2 := by
  let γ : ℝ → H := fun s ↦ (1 - s) • u₂ + s • u₁
  let φ : ℝ → ℝ := f ∘ γ
  let B : ℝ → ℝ := fun t ↦ f u₂ + t * ⟪gradient f u₂, u₁ - u₂⟫ + L * ‖u₁ - u₂‖ ^ 2 * (t * t / 2)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦
    hΩ hu₂ hu₁ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ ⟪gradient f (γ t), u₁ - u₂⟫ t := fun t ht ↦ by
    have hg := (hf (γ t) (hγ_mem t ht)).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hg
    simpa using HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t hg (hasDerivAt_seg u₂ u₁ t)
  have hB : ∀ t : ℝ, HasDerivAt B (⟪gradient f u₂, u₁ - u₂⟫ + L * ‖u₁ - u₂‖ ^ 2 * t) t :=
    fun t ↦ by
      have hid := (hasDerivAt_id' t).mul_const ⟪gradient f u₂, u₁ - u₂⟫
      rw [one_mul] at hid
      have hss : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
        HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
      have hcm := (hss.div_const (2 : ℝ)).const_mul (L * ‖u₁ - u₂‖ ^ 2)
      rw [show L * ‖u₁ - u₂‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖u₁ - u₂‖ ^ 2 * t by ring] at hcm
      exact (hid.const_add (f u₂)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradient f (γ t), u₁ - u₂⟫ ≤ ⟪gradient f u₂, u₁ - u₂⟫ + L * ‖u₁ - u₂‖ ^ 2 * t := by
    intro t ht
    have ht_mem : γ t ∈ Ω := hγ_mem t ⟨ht.1, ht.2.le⟩
    have hcs := real_inner_le_norm (gradient f (γ t) - gradient f u₂) (u₁ - u₂)
    rw [inner_sub_left] at hcs
    have hlt := hlip (γ t) ht_mem u₂ hu₂
    have hsub : γ t - u₂ = t • (u₁ - u₂) := by dsimp [γ]; module
    have hmul : ‖gradient f (γ t) - gradient f u₂‖ * ‖u₁ - u₂‖ ≤ L * ‖u₁ - u₂‖ ^ 2 * t := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlt
      nlinarith [mul_le_mul_of_nonneg_right hlt (norm_nonneg (u₁ - u₂))]
    linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [φ, γ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f u₁ := by simp [φ, γ]
  have hB1 : B 1 = linearization f u₁ u₂ + (L / 2) * ‖u₁ - u₂‖ ^ 2 := by
    simp only [B, linearization_def]; ring
  rw [hφ1, hB1] at hle
  linarith

/-- Lower quadratic descent bound `-(L / 2) * ‖u₁ - u₂‖ ^ 2 ≤ f u₁ - linearization f u₁ u₂`
for `u₁, u₂ ∈ Ω` when `Ω` is convex, `f` is Fréchet differentiable on `Ω`, and `gradient f` is
`L`-Lipschitz on `Ω`. -/
theorem neg_le_sub_linearization {f : H → ℝ} {Ω : Set H} {L : ℝ}
    (hΩ : Convex ℝ Ω) (hf : ∀ u ∈ Ω, DifferentiableAt ℝ f u)
    (hlip : ∀ u₁ ∈ Ω, ∀ u₂ ∈ Ω, ‖gradient f u₁ - gradient f u₂‖ ≤ L * ‖u₁ - u₂‖)
    {u₁ u₂ : H} (hu₁ : u₁ ∈ Ω) (hu₂ : u₂ ∈ Ω) :
    -(L / 2) * ‖u₁ - u₂‖ ^ 2 ≤ f u₁ - linearization f u₁ u₂ := by
  have hneg_grad : ∀ x ∈ Ω, gradient (-f) x = -gradient f x := by
    intro x hx
    have hg : HasGradientAt (-f) (-gradient f x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa using (hasGradientAt_iff_hasFDerivAt.1 (hf x hx).hasGradientAt).neg
    exact hg.gradient
  have hneg_diff : ∀ u ∈ Ω, DifferentiableAt ℝ (-f) u := fun u hu ↦ (hf u hu).neg
  have hneg_lip : ∀ v₁ ∈ Ω, ∀ v₂ ∈ Ω, ‖gradient (-f) v₁ - gradient (-f) v₂‖ ≤ L * ‖v₁ - v₂‖ := by
    intro v₁ hv₁ v₂ hv₂
    rw [hneg_grad v₁ hv₁, hneg_grad v₂ hv₂,
      show -gradient f v₁ - -gradient f v₂ = -(gradient f v₁ - gradient f v₂) by abel, norm_neg]
    exact hlip v₁ hv₁ v₂ hv₂
  have hup := sub_linearization_le hΩ hneg_diff hneg_lip hu₁ hu₂
  simp only [linearization_def, Pi.neg_apply, hneg_grad u₂ hu₂, inner_neg_left] at hup ⊢
  linarith

/-- Two-sided quadratic descent inequality
`|f u₁ - linearization f u₁ u₂| ≤ (L / 2) * ‖u₁ - u₂‖ ^ 2` for `u₁, u₂ ∈ Ω`. -/
theorem abs_sub_linearization_le {f : H → ℝ} {Ω : Set H} {L : ℝ}
    (hΩ : Convex ℝ Ω) (hf : ∀ u ∈ Ω, DifferentiableAt ℝ f u)
    (hlip : ∀ u₁ ∈ Ω, ∀ u₂ ∈ Ω, ‖gradient f u₁ - gradient f u₂‖ ≤ L * ‖u₁ - u₂‖)
    {u₁ u₂ : H} (hu₁ : u₁ ∈ Ω) (hu₂ : u₂ ∈ Ω) :
    |f u₁ - linearization f u₁ u₂| ≤ (L / 2) * ‖u₁ - u₂‖ ^ 2 := by
  refine abs_le.2 ⟨?_, sub_linearization_le hΩ hf hlip hu₁ hu₂⟩
  have hlow := neg_le_sub_linearization hΩ hf hlip hu₁ hu₂
  linarith [show -(L / 2 * ‖u₁ - u₂‖ ^ 2) = -(L / 2) * ‖u₁ - u₂‖ ^ 2 by ring]

/-- `L` belongs to `lowerCurvatureSet f Ω` under `L`-Lipschitz gradients on convex `Ω`. -/
theorem mem_lowerCurvatureSet_of_lipschitz {f : H → ℝ} {Ω : Set H} {L : ℝ}
    (hΩ : Convex ℝ Ω) (hf : ∀ u ∈ Ω, DifferentiableAt ℝ f u) (hL : 0 ≤ L)
    (hlip : ∀ u₁ ∈ Ω, ∀ u₂ ∈ Ω, ‖gradient f u₁ - gradient f u₂‖ ≤ L * ‖u₁ - u₂‖) :
    L ∈ lowerCurvatureSet f Ω :=
  ⟨hL, fun _ hu₁ _ hu₂ ↦ neg_le_sub_linearization hΩ hf hlip hu₁ hu₂⟩

/-- `lowerCurvatureSet f Ω` is bounded below by `0`. -/
theorem bddBelow_lowerCurvatureSet (f : H → ℝ) (Ω : Set H) :
    BddBelow (lowerCurvatureSet f Ω) :=
  ⟨0, fun _ hm ↦ hm.1⟩

/-- `lowerCurvatureSet f Ω` is closed in `ℝ`. -/
theorem isClosed_lowerCurvatureSet (f : H → ℝ) (Ω : Set H) :
    IsClosed (lowerCurvatureSet f Ω) := by
  have heq : lowerCurvatureSet f Ω =
      Ici (0 : ℝ) ∩ ⋂ (u₁ ∈ Ω) (u₂ ∈ Ω),
        {m : ℝ | -(m / 2) * ‖u₁ - u₂‖ ^ 2 ≤ f u₁ - linearization f u₁ u₂} := by
    ext m
    simp [lowerCurvatureSet_def]
  rw [heq]
  refine isClosed_Ici.inter (isClosed_biInter fun u₁ _ ↦ isClosed_biInter fun u₂ _ ↦ ?_)
  exact isClosed_le (by fun_prop) continuous_const

/-- `lowerCurvatureModulus f Ω` attains the infimum in `lowerCurvatureSet f Ω`. -/
theorem lowerCurvatureModulus_mem {f : H → ℝ} {Ω : Set H} {L : ℝ}
    (hΩ : Convex ℝ Ω) (hf : ∀ u ∈ Ω, DifferentiableAt ℝ f u) (hL : 0 ≤ L)
    (hlip : ∀ u₁ ∈ Ω, ∀ u₂ ∈ Ω, ‖gradient f u₁ - gradient f u₂‖ ≤ L * ‖u₁ - u₂‖) :
    lowerCurvatureModulus f Ω ∈ lowerCurvatureSet f Ω :=
  (isClosed_lowerCurvatureSet f Ω).csInf_mem
    ⟨L, mem_lowerCurvatureSet_of_lipschitz hΩ hf hL hlip⟩
    (bddBelow_lowerCurvatureSet f Ω)

/-- Nonnegativity `0 ≤ lowerCurvatureModulus f Ω`. -/
theorem lowerCurvatureModulus_nonneg (f : H → ℝ) (Ω : Set H) :
    0 ≤ lowerCurvatureModulus f Ω :=
  Real.sInf_nonneg fun _ hm ↦ hm.1

/-- Upper bound `lowerCurvatureModulus f Ω ≤ L`. -/
theorem lowerCurvatureModulus_le {f : H → ℝ} {Ω : Set H} {L : ℝ}
    (hΩ : Convex ℝ Ω) (hf : ∀ u ∈ Ω, DifferentiableAt ℝ f u) (hL : 0 ≤ L)
    (hlip : ∀ u₁ ∈ Ω, ∀ u₂ ∈ Ω, ‖gradient f u₁ - gradient f u₂‖ ≤ L * ‖u₁ - u₂‖) :
    lowerCurvatureModulus f Ω ≤ L :=
  csInf_le (bddBelow_lowerCurvatureSet f Ω)
    (mem_lowerCurvatureSet_of_lipschitz hΩ hf hL hlip)

/-- Lower curvature inequality for `\underline{m} = lowerCurvatureModulus f Ω` on `Ω`. -/
theorem lowerCurvatureModulus_spec {f : H → ℝ} {Ω : Set H} {L : ℝ}
    (hΩ : Convex ℝ Ω) (hf : ∀ u ∈ Ω, DifferentiableAt ℝ f u) (hL : 0 ≤ L)
    (hlip : ∀ u₁ ∈ Ω, ∀ u₂ ∈ Ω, ‖gradient f u₁ - gradient f u₂‖ ≤ L * ‖u₁ - u₂‖)
    {u₁ u₂ : H} (hu₁ : u₁ ∈ Ω) (hu₂ : u₂ ∈ Ω) :
    -(lowerCurvatureModulus f Ω / 2) * ‖u₁ - u₂‖ ^ 2 ≤ f u₁ - linearization f u₁ u₂ :=
  (lowerCurvatureModulus_mem hΩ hf hL hlip).2 u₁ hu₁ u₂ hu₂

/-- Characterization `\underline{m} = 0 ↔ ConvexOn ℝ Ω f` on convex `Ω`. -/
theorem lowerCurvatureModulus_eq_zero_iff_convexOn {f : H → ℝ} {Ω : Set H} {L : ℝ}
    (hΩ : Convex ℝ Ω) (hf : ∀ u ∈ Ω, DifferentiableAt ℝ f u) (hL : 0 ≤ L)
    (hlip : ∀ u₁ ∈ Ω, ∀ u₂ ∈ Ω, ‖gradient f u₁ - gradient f u₂‖ ≤ L * ‖u₁ - u₂‖) :
    lowerCurvatureModulus f Ω = 0 ↔ ConvexOn ℝ Ω f := by
  constructor
  · intro hm0
    refine ⟨hΩ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z := a • x + b • y
    have hz : z ∈ Ω := hΩ hx hy ha hb hab
    have h1 := lowerCurvatureModulus_spec hΩ hf hL hlip hx hz
    have h2 := lowerCurvatureModulus_spec hΩ hf hL hlip hy hz
    rw [hm0] at h1 h2
    simp only [zero_div, neg_zero, zero_mul, linearization_def] at h1 h2
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      have h1z : (a + b) • z = a • x + b • y := by rw [hab, one_smul]
      calc a • (x - z) + b • (y - z)
          = (a • x + b • y) - (a + b) • z := by module
        _ = 0 := by rw [h1z, sub_self]
    have hinner : a * ⟪gradient f z, x - z⟫ + b * ⟪gradient f z, y - z⟫ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
        inner_zero_right]
    have hm1 := mul_le_mul_of_nonneg_left h1 ha
    have hm2 := mul_le_mul_of_nonneg_left h2 hb
    have hsum : (a + b) * f z + (a * ⟪gradient f z, x - z⟫ + b * ⟪gradient f z, y - z⟫) ≤
        a * f x + b * f y := by linarith
    rw [hab, one_mul, hinner, add_zero] at hsum
    simpa [smul_eq_mul] using hsum
  · intro hconv
    refine le_antisymm (csInf_le (bddBelow_lowerCurvatureSet f Ω) ⟨le_rfl, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩)
      (lowerCurvatureModulus_nonneg f Ω)
    simp only [zero_div, neg_zero, zero_mul, linearization_def]
    let φ : ℝ → ℝ := f ∘ fun s : ℝ ↦ (1 - s) • u₂ + s • u₁
    have hderiv : HasDerivAt φ ⟪gradient f u₂, u₁ - u₂⟫ 0 := by
      have hg := (hf u₂ hu₂).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt] at hg
      have hg' : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradient f u₂))
          ((1 - (0 : ℝ)) • u₂ + (0 : ℝ) • u₁) := by
        simpa only [sub_zero, one_smul, zero_smul, add_zero] using hg
      simpa [φ] using HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (0 : ℝ) hg' (hasDerivAt_seg u₂ u₁ 0)
    have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪gradient f u₂, u₁ - u₂⟫) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hderiv.hasDerivWithinAt
    have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope φ 0 t ≤ f u₁ - f u₂ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hct := hconv.2 hu₂ hu₁ (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [slope_def_field, φ, Function.comp_apply, sub_zero, one_smul, zero_smul,
        add_zero, smul_eq_mul] at hct ⊢
      rw [div_le_iff₀ ht.1]
      nlinarith
    linarith [le_of_tendsto hslope_lim hslope_le]

end SmoothnessAndCurvature

section NesterovWeights

/-- Lower bound `((k : ℝ) + 1) / 4 ≤ TauCeti.nesterovWeight k` (Equation (13)). -/
theorem nesterovWeight_ge_quarter_add_one (k : ℕ) :
    ((k : ℝ) + 1) / 4 ≤ TauCeti.nesterovWeight k := by
  have h := TauCeti.half_add_two_le_nesterovWeight k
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

/-- Upper bound `TauCeti.nesterovWeight k ≤ 1 + (k : ℝ)` (Equation (14)). -/
theorem nesterovWeight_le_one_add (k : ℕ) :
    TauCeti.nesterovWeight k ≤ 1 + (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.nesterovWeight_succ, Nat.cast_add, Nat.cast_one]
    have ha_nonneg : 0 ≤ TauCeti.nesterovWeight k := (TauCeti.nesterovWeight_pos k).le
    have hrad : 1 + 4 * TauCeti.nesterovWeight k ^ 2 ≤ (1 + 2 * TauCeti.nesterovWeight k) ^ 2 := by
      nlinarith
    have hsqrt : Real.sqrt (1 + 4 * TauCeti.nesterovWeight k ^ 2) ≤
        1 + 2 * TauCeti.nesterovWeight k :=
      Real.sqrt_le_iff.2 ⟨by positivity, hrad⟩
    linarith

/-- Boundedness `1 ≤ a_{k+1} / a_k ≤ 2` of consecutive Nesterov weight ratios. -/
theorem nesterovWeight_ratio_mem_Icc (k : ℕ) :
    TauCeti.nesterovWeight (k + 1) / TauCeti.nesterovWeight k ∈ Icc (1 : ℝ) 2 := by
  have ha_pos : 0 < TauCeti.nesterovWeight k := TauCeti.nesterovWeight_pos k
  have ha_ge1 : 1 ≤ TauCeti.nesterovWeight k := TauCeti.one_le_nesterovWeight k
  refine ⟨(one_le_div ha_pos).2 (TauCeti.nesterovWeight_strictMono (Nat.lt_succ_self k)).le,
    (div_le_iff₀ ha_pos).2 ?_⟩
  rw [TauCeti.nesterovWeight_succ]
  have hrad : 1 + 4 * TauCeti.nesterovWeight k ^ 2 ≤ (4 * TauCeti.nesterovWeight k - 1) ^ 2 := by
    nlinarith
  have hsqrt : Real.sqrt (1 + 4 * TauCeti.nesterovWeight k ^ 2) ≤
      4 * TauCeti.nesterovWeight k - 1 :=
    Real.sqrt_le_iff.2 ⟨by linarith, hrad⟩
  linarith

/-- Asymptotic convergence `a_{k+1} / a_k → 1` as `k → ∞` (Proposition 2.2). -/
theorem tendsto_nesterovWeight_ratio :
    Tendsto (fun k : ℕ ↦ TauCeti.nesterovWeight (k + 1) / TauCeti.nesterovWeight k)
      atTop (𝓝 1) := by
  have hsq : ∀ k : ℕ,
      (TauCeti.nesterovWeight (k + 1) / TauCeti.nesterovWeight k) ^ 2 =
        1 + (TauCeti.nesterovWeight (k + 1) / TauCeti.nesterovWeight k) /
          TauCeti.nesterovWeight k := by
    intro k
    have ha_ne : TauCeti.nesterovWeight k ≠ 0 := (TauCeti.nesterovWeight_pos k).ne'
    have hrec := TauCeti.nesterovWeight_sq_sub k
    field_simp
    linarith
  have hinv_tendsto : Tendsto (fun k : ℕ ↦ (TauCeti.nesterovWeight k)⁻¹) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero (g := fun k : ℕ ↦ 4 / ((k : ℝ) + 1))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (inv_nonneg.2 (TauCeti.nesterovWeight_pos k).le)]
      have hpos : (0 : ℝ) < ((k : ℝ) + 1) / 4 := by positivity
      calc (TauCeti.nesterovWeight k)⁻¹
          ≤ (((k : ℝ) + 1) / 4)⁻¹ := inv_anti₀ hpos (nesterovWeight_ge_quarter_add_one k)
        _ = 4 / ((k : ℝ) + 1) := by field_simp
    · simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have herr_tendsto :
      Tendsto (fun k : ℕ ↦ (TauCeti.nesterovWeight (k + 1) / TauCeti.nesterovWeight k) /
        TauCeti.nesterovWeight k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero (g := fun k : ℕ ↦ 2 * (TauCeti.nesterovWeight k)⁻¹)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hinv_tendsto.const_mul 2)
    have hr := nesterovWeight_ratio_mem_Icc k
    have ha_nonneg : 0 ≤ TauCeti.nesterovWeight k := (TauCeti.nesterovWeight_pos k).le
    rw [div_eq_mul_inv,
      Real.norm_of_nonneg (mul_nonneg (by linarith [hr.1]) (inv_nonneg.2 ha_nonneg))]
    exact mul_le_mul_of_nonneg_right hr.2 (inv_nonneg.2 ha_nonneg)
  have hsq_tendsto :
      Tendsto (fun k : ℕ ↦ (TauCeti.nesterovWeight (k + 1) / TauCeti.nesterovWeight k) ^ 2)
        atTop (𝓝 1) := by
    simp_rw [hsq]
    simpa using tendsto_const_nhds.add herr_tendsto
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [sub_self] using hsq_tendsto.sub_const (1 : ℝ))
  have hr := nesterovWeight_ratio_mem_Icc k
  rw [Real.norm_of_nonneg (sub_nonneg.2 hr.1)]
  have hsum_ge : (2 : ℝ) ≤ TauCeti.nesterovWeight (k + 1) / TauCeti.nesterovWeight k + 1 := by
    linarith [hr.1]
  nlinarith

end NesterovWeights

section AlgorithmInvariants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsMFISTASeq

variable {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
  {y x v : ℕ → H} {Lseq : ℕ → ℝ}

/-- Every iterate `y k` (`k ≥ 0`) belongs to `dom h`. -/
theorem y_mem_dom (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq) (hy₀ : h y₀ ≠ ⊤) (k : ℕ) :
    h (y k) ≠ ⊤ := by
  cases k with
  | zero => simpa [hs.1] using hy₀
  | succ m => exact (hs.2.2.2.1 (m + 1) (Nat.succ_pos m)).1

/-- Every iterate `x k` (`k ≥ 1`) belongs to `Ω`. -/
theorem x_mem (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq) (hp : IsSmoothCompositeProblem f h Ω L C)
    (hy₀ : h y₀ ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    x k ∈ Ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  cases m with
  | zero =>
    rw [hs.2.1]
    exact hp.dom_subset hy₀
  | succ j =>
    rw [hs.2.2.2.2.2.1 (j + 1) (Nat.succ_pos j)]
    exact Optimization.metricProj_mem ⟨y₀, hp.dom_subset hy₀⟩ hp.isClosed_set hp.convex_set _

/-- First-order subdifferential inclusion `v k - gradient f (y k) ∈ ∂h(y k)` for `k ≥ 1`. -/
theorem v_sub_grad_mem_subdifferential (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    v k - gradient f (y k) ∈ Optimization.erealSubdifferential h (y k) := by
  have hyk : h (y k) ≠ ⊤ := hs.y_mem_dom hy₀ k
  rw [Optimization.mem_erealSubdifferential_iff]
  refine ⟨hp.isProper.ne_bot (y k), hyk, fun z ↦ ?_⟩
  rcases eq_or_ne (h z) ⊤ with hz_top | hz_top
  · rw [hz_top]; exact le_top
  rw [← EReal.coe_toReal hyk (hp.isProper.ne_bot (y k)),
    ← EReal.coe_toReal hz_top (hp.isProper.ne_bot z), ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hdom_conv : Convex ℝ {w : H | h w ≠ ⊤} := TauCeti.convex_setOf_ne_top hp.convex_epigraph
  have htoReal_conv : ConvexOn ℝ {w : H | h w ≠ ⊤} (fun w ↦ (h w).toReal) :=
    TauCeti.convexOn_toReal hp.convex_epigraph hp.isProper.ne_bot
  set g_k := perturbedQuadGrad f (Lseq k) (y (k - 1)) (x k)
  have hopt := (hs.2.2.2.1 k hk).2
  have hline : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ ⟪g_k, z - y k⟫ + ((h z).toReal - (h (y k)).toReal) +
        2 * L * (t * ‖z - y k‖ ^ 2 + 2 * ⟪y k - x k, z - y k⟫) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.2 ht.2
    set zt := (1 - t) • y k + t • z
    have hzt_mem : zt ∈ {w : H | h w ≠ ⊤} :=
      hdom_conv hyk hz_top ht1.le ht0.le (sub_add_cancel 1 t)
    have hmin := hopt zt hzt_mem
    simp only [perturbedQuadLinearization_def] at hmin
    change perturbedQuad f (Lseq k) (y (k - 1)) (x k) + ⟪g_k, y k - x k⟫ + (h (y k)).toReal +
        2 * L * ‖y k - x k‖ ^ 2 ≤
      perturbedQuad f (Lseq k) (y (k - 1)) (x k) + ⟪g_k, zt - x k⟫ + (h zt).toReal +
        2 * L * ‖zt - x k‖ ^ 2 at hmin
    have hconv_h := htoReal_conv.2 hyk hz_top ht1.le ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv_h
    change (h zt).toReal ≤ (1 - t) * (h (y k)).toReal + t * (h z).toReal at hconv_h
    have hzt_sub_yk : zt - y k = t • (z - y k) := by dsimp [zt]; module
    have hzt_sub_xk : zt - x k = (y k - x k) + t • (z - y k) := by
      rw [← hzt_sub_yk]; abel
    have hinner_diff : ⟪g_k, zt - x k⟫ - ⟪g_k, y k - x k⟫ = t * ⟪g_k, z - y k⟫ := by
      rw [hzt_sub_xk, inner_add_right, real_inner_smul_right]; ring
    have hnorm_diff : ‖zt - x k‖ ^ 2 - ‖y k - x k‖ ^ 2 =
        t * (t * ‖z - y k‖ ^ 2 + 2 * ⟪y k - x k, z - y k⟫) := by
      rw [hzt_sub_xk, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht0.le,
        real_inner_smul_right]
      ring
    have hL := hp.lip_nonneg
    have hmul : 0 ≤ t * (⟪g_k, z - y k⟫ + ((h z).toReal - (h (y k)).toReal) +
        2 * L * (t * ‖z - y k‖ ^ 2 + 2 * ⟪y k - x k, z - y k⟫)) := by
      nlinarith
    exact nonneg_of_mul_nonneg_right hmul ht0
  have ht_tendsto : Tendsto
      (fun t : ℝ ↦ ⟪g_k, z - y k⟫ + ((h z).toReal - (h (y k)).toReal) +
        2 * L * (t * ‖z - y k‖ ^ 2 + 2 * ⟪y k - x k, z - y k⟫))
      (𝓝[>] 0)
      (𝓝 (⟪g_k, z - y k⟫ + ((h z).toReal - (h (y k)).toReal) +
        2 * L * (0 * ‖z - y k‖ ^ 2 + 2 * ⟪y k - x k, z - y k⟫))) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
  have hlim : 0 ≤ ⟪g_k, z - y k⟫ + ((h z).toReal - (h (y k)).toReal) +
      4 * L * ⟪y k - x k, z - y k⟫ := by
    have hge := ge_of_tendsto ht_tendsto (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using hline t ht)
    linarith
  have hv_eq : v k - gradient f (y k) = -(g_k + (4 * L) • (y k - x k)) := by
    rw [hs.2.2.2.2.1 k hk]
    simp only [g_k, perturbedQuadGrad_def]
    module
  rw [hv_eq, inner_neg_left, inner_add_left, real_inner_smul_left]
  linarith

/-- Nonnegativity `0 ≤ Lseq k` for all `k ≥ 1` (Remark 2.1). -/
theorem Lseq_nonneg (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ Lseq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  cases m with
  | zero => rw [hs.2.2.1]
  | succ j =>
    rw [hs.2.2.2.2.2.2 (j + 1) (Nat.succ_pos j)]
    exact le_max_left 0 _

/-- Upper bound `Lseq k ≤ lowerCurvatureModulus f Ω` for all `k ≥ 1` (Remark 2.1). -/
theorem Lseq_le_lowerCurvatureModulus (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    Lseq k ≤ lowerCurvatureModulus f Ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  cases m with
  | zero =>
    rw [hs.2.2.1]
    exact lowerCurvatureModulus_nonneg f Ω
  | succ j =>
    rw [hs.2.2.2.2.2.2 (j + 1) (Nat.succ_pos j)]
    refine max_le (lowerCurvatureModulus_nonneg f Ω) ?_
    simp only [adaptiveCurvatureRatio_def]
    split_ifs with hne
    · have hy_mem : y (j + 1) ∈ Ω := hp.dom_subset (hs.y_mem_dom hy₀ (j + 1))
      have hx_mem : x (j + 2) ∈ Ω := hs.x_mem hp hy₀ (by omega)
      have hcurv := lowerCurvatureModulus_spec hp.convex_set (fun _ ↦ hp.differentiableAt)
        hp.lip_nonneg hp.2.2.2.2.1 hy_mem hx_mem
      have hpos : 0 < ‖y (j + 1) - x (j + 2)‖ ^ 2 := sq_pos_of_ne_zero hne
      rw [div_le_iff₀ hpos]
      nlinarith
    · exact lowerCurvatureModulus_nonneg f Ω

/-- Upper bound `Lseq k ≤ L` for all `k ≥ 1` (Remark 2.1). -/
theorem Lseq_le (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    Lseq k ≤ L :=
  (hs.Lseq_le_lowerCurvatureModulus hp hy₀ hk).trans
    (lowerCurvatureModulus_le hp.convex_set (fun _ ↦ hp.differentiableAt)
      hp.lip_nonneg hp.2.2.2.2.1)

/-- Convexity detection: when `f` is convex on `Ω`, `Lseq k = 0` for all `k ≥ 1` (Remark 2.1). -/
theorem Lseq_eq_zero_of_convexOn (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hf_conv : ConvexOn ℝ Ω f) {k : ℕ} (hk : 1 ≤ k) :
    Lseq k = 0 := by
  have hm0 := (lowerCurvatureModulus_eq_zero_iff_convexOn hp.convex_set
    (fun _ ↦ hp.differentiableAt) hp.lip_nonneg hp.2.2.2.2.1).2 hf_conv
  linarith [hs.Lseq_nonneg hk, hm0 ▸ hs.Lseq_le_lowerCurvatureModulus hp hy₀ hk]

end IsMFISTASeq

end AlgorithmInvariants

section TechnicalPreliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Proposition 3.1**: Lower and upper quadratic curvature bounds on `f_k` at `x_k` for
`k ≥ 1` and `y ∈ Ω`, where `\hat{L}_k(y) = 0` if `y = y_{k-1}` and `(L_k - \underline{m}) / 2`
otherwise. -/
theorem upper_lower_bound_fk {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) {z : H} (hz : z ∈ Ω) :
    (@ite ℝ (z = y (k - 1)) (Classical.propDecidable _) 0
        ((Lseq k - lowerCurvatureModulus f Ω) / 2)) * ‖z - x k‖ ^ 2 ≤
      perturbedQuad f (Lseq k) (y (k - 1)) z -
        perturbedQuadLinearization f (Lseq k) (y (k - 1)) z (x k) ∧
    perturbedQuad f (Lseq k) (y (k - 1)) z -
        perturbedQuadLinearization f (Lseq k) (y (k - 1)) z (x k) ≤
      L * ‖z - x k‖ ^ 2 := by
  have hxk : x k ∈ Ω := hs.x_mem hp hy₀ hk
  have hid : perturbedQuad f (Lseq k) (y (k - 1)) z -
      perturbedQuadLinearization f (Lseq k) (y (k - 1)) z (x k) =
      f z - linearization f z (x k) + (Lseq k / 2) * ‖z - x k‖ ^ 2 := by
    simp only [perturbedQuad_def, perturbedQuadLinearization_def, perturbedQuadGrad_def,
      linearization_def]
    have htri := norm_sub_sq_triangle (x k) z (y (k - 1))
    rw [norm_sub_rev (x k) z, show x k - z = -(z - x k) by abel, inner_neg_left,
      real_inner_comm (x k - y (k - 1)) (z - x k)] at htri
    rw [inner_add_left, real_inner_smul_left]
    linear_combination -(Lseq k / 2) * htri
  rw [hid]
  refine ⟨?_, ?_⟩
  · split_ifs with hzy
    · subst hzy
      rw [zero_mul]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
      cases m with
      | zero =>
        simp only [Nat.reduceSubDiff]
        have hx1 : x 1 = y 0 := hs.2.1.trans hs.1.symm
        rw [hx1]; simp
      | succ j =>
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        have hstep := hs.2.2.2.2.2.2 (j + 1) (Nat.succ_pos j)
        have hge_ratio : adaptiveCurvatureRatio f (y (j + 1)) (x (j + 2)) ≤ Lseq (j + 2) := by
          rw [hstep]; exact le_max_right 0 _
        simp only [adaptiveCurvatureRatio_def] at hge_ratio
        split_ifs at hge_ratio with hne
        · have hpos : 0 < ‖y (j + 1) - x (j + 2)‖ ^ 2 := sq_pos_of_ne_zero hne
          have hmul := (div_le_iff₀ hpos).1 hge_ratio
          linarith
        · have h0 : ‖y (j + 1) - x (j + 2)‖ = 0 := not_ne_iff.1 hne
          have heq : y (j + 1) = x (j + 2) := sub_eq_zero.1 (norm_eq_zero.1 h0)
          rw [heq]; simp
    · have hcurv := lowerCurvatureModulus_spec hp.convex_set (fun _ ↦ hp.differentiableAt)
        hp.lip_nonneg hp.2.2.2.2.1 hz hxk
      linarith
  · have hup := sub_linearization_le hp.convex_set (fun _ ↦ hp.differentiableAt)
      hp.2.2.2.2.1 hz hxk
    have hLk := hs.Lseq_le hp hy₀ hk
    nlinarith [sq_nonneg ‖z - x k‖]

/-- **Proposition 3.2**: Fundamental step inequality for `f_k + h` at `y_k` against any
`z ∈ dom h` (`k ≥ 1`). -/
theorem convexity_fk_bound {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) {z : H} (hz : h z ≠ ⊤) :
    perturbedQuad f (Lseq k) (y (k - 1)) (y k) + (h (y k)).toReal -
        perturbedQuad f (Lseq k) (y (k - 1)) z - (h z).toReal + L * ‖y k - x k‖ ^ 2 ≤
      2 * L * (‖z - x k‖ ^ 2 - ‖z - y k‖ ^ 2) -
        (@ite ℝ (z = y (k - 1)) (Classical.propDecidable _) 0
          ((Lseq k - lowerCurvatureModulus f Ω) / 2)) * ‖z - x k‖ ^ 2 := by
  have hyk : h (y k) ≠ ⊤ := hs.y_mem_dom hy₀ k
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (hs.v_sub_grad_mem_subdifferential hp hy₀ hk) hz
  rw [innerₗ_apply_apply, hs.2.2.2.2.1 k hk] at hsub
  have hv_eq : gradient f (y k) - gradient f (x k) +
      Lseq k • (y (k - 1) - x k) + (4 * L) • (x k - y k) - gradient f (y k) =
      -(perturbedQuadGrad f (Lseq k) (y (k - 1)) (x k) + (4 * L) • (y k - x k)) := by
    simp only [perturbedQuadGrad_def]; module
  rw [hv_eq, inner_neg_right, inner_add_right, real_inner_smul_right,
    real_inner_comm (perturbedQuadGrad f (Lseq k) (y (k - 1)) (x k)) (z - y k),
    real_inner_comm (y k - x k) (z - y k)] at hsub
  have hg_split : ⟪perturbedQuadGrad f (Lseq k) (y (k - 1)) (x k), z - y k⟫ =
      ⟪perturbedQuadGrad f (Lseq k) (y (k - 1)) (x k), z - x k⟫ -
        ⟪perturbedQuadGrad f (Lseq k) (y (k - 1)) (x k), y k - x k⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have hthree : 2 * ⟪y k - x k, z - y k⟫ =
      ‖z - x k‖ ^ 2 - ‖y k - x k‖ ^ 2 - ‖z - y k‖ ^ 2 := by
    have h1 : z - x k = (y k - x k) + (z - y k) := by abel
    rw [h1, norm_add_sq_real]; ring
  have hstrong : perturbedQuadLinearization f (Lseq k) (y (k - 1)) (y k) (x k) +
      (h (y k)).toReal + 2 * L * ‖y k - x k‖ ^ 2 + 2 * L * ‖z - y k‖ ^ 2 ≤
      perturbedQuadLinearization f (Lseq k) (y (k - 1)) z (x k) +
      (h z).toReal + 2 * L * ‖z - x k‖ ^ 2 := by
    simp only [perturbedQuadLinearization_def]
    have hL := hp.lip_nonneg
    nlinarith
  have hlow_z := (upper_lower_bound_fk hs hp hy₀ hk (hp.dom_subset hz)).1
  have hup_yk := (upper_lower_bound_fk hs hp hy₀ hk (hp.dom_subset hyk)).2
  linarith

/-- **Proposition 3.3**: Nesterov momentum algebraic-projection bound for `k ≥ 2` and any
`yStar ∈ Ω`. -/
theorem technical_momentum_bound {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {k : ℕ} (hk : 2 ≤ k) {yStar : H} (hyStar : yStar ∈ Ω) :
    TauCeti.nesterovWeight (k - 1) * (TauCeti.nesterovWeight (k - 1) - 1) *
        (‖y (k - 1) - x k‖ ^ 2 - ‖y (k - 1) - y k‖ ^ 2) +
      TauCeti.nesterovWeight (k - 1) * (‖x k - yStar‖ ^ 2 - ‖y k - yStar‖ ^ 2) ≤
      ‖TauCeti.nesterovWeight (k - 2) • (y (k - 1) - y (k - 2)) + y (k - 2) - yStar‖ ^ 2 -
        ‖TauCeti.nesterovWeight (k - 1) • (y k - y (k - 1)) + y (k - 1) - yStar‖ ^ 2 := by
  set a1 := TauCeti.nesterovWeight (k - 1)
  set a2 := TauCeti.nesterovWeight (k - 2)
  have ha1_pos : 0 < a1 := TauCeti.nesterovWeight_pos (k - 1)
  have ha1_ne : a1 ≠ 0 := ha1_pos.ne'
  have ha1_ge1 : 1 ≤ a1 := TauCeti.one_le_nesterovWeight (k - 1)
  have halg : a1 * (a1 - 1) * (‖y (k - 1) - x k‖ ^ 2 - ‖y (k - 1) - y k‖ ^ 2) +
      a1 * (‖x k - yStar‖ ^ 2 - ‖y k - yStar‖ ^ 2) =
      ‖a1 • x k - ((a1 - 1) • y (k - 1) + yStar)‖ ^ 2 -
        ‖a1 • y k - ((a1 - 1) • y (k - 1) + yStar)‖ ^ 2 := by
    have hnorm1 : ‖y (k - 1) - y k‖ ^ 2 =
        ‖y (k - 1) - x k‖ ^ 2 + 2 * ⟪y (k - 1) - x k, x k - y k⟫ + ‖x k - y k‖ ^ 2 := by
      have h1 : y (k - 1) - y k = (y (k - 1) - x k) + (x k - y k) := by abel
      rw [h1, norm_add_sq_real]
    have hnorm2 : ‖y k - yStar‖ ^ 2 =
        ‖x k - yStar‖ ^ 2 - 2 * ⟪x k - y k, x k - yStar⟫ + ‖x k - y k‖ ^ 2 := by
      have h1 : y k - yStar = (x k - yStar) - (x k - y k) := by abel
      rw [h1, norm_sub_sq_real, real_inner_comm (x k - yStar) (x k - y k)]
    have htri := norm_sub_sq_triangle (a1 • x k) (a1 • y k) ((a1 - 1) • y (k - 1) + yStar)
    have hvec1 : a1 • x k - a1 • y k = a1 • (x k - y k) := (smul_sub a1 (x k) (y k)).symm
    have hvec2 : a1 • x k - ((a1 - 1) • y (k - 1) + yStar) =
        -((a1 - 1) • (y (k - 1) - x k)) + (x k - yStar) := by module
    rw [hvec1, hvec2, norm_smul, Real.norm_of_nonneg ha1_pos.le, real_inner_smul_left,
      inner_add_right, inner_neg_right, real_inner_smul_right,
      real_inner_comm (y (k - 1) - x k) (x k - y k)] at htri
    rw [← hvec2] at htri
    rw [hnorm1, hnorm2]
    linear_combination -htri
  have hrhs_eq : ‖a1 • y k - ((a1 - 1) • y (k - 1) + yStar)‖ ^ 2 =
      ‖a1 • (y k - y (k - 1)) + y (k - 1) - yStar‖ ^ 2 := by
    congr 2; module
  have hconvex_mem : (1 - a1⁻¹) • y (k - 1) + a1⁻¹ • yStar ∈ Ω := by
    have hykm1 : y (k - 1) ∈ Ω := hp.dom_subset (hs.y_mem_dom hy₀ (k - 1))
    have hc1 : 0 ≤ 1 - a1⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ ha1_ge1)
    have hc2 : 0 ≤ a1⁻¹ := inv_nonneg.2 ha1_pos.le
    exact hp.convex_set hykm1 hyStar hc1 hc2 (sub_add_cancel 1 a1⁻¹)
  have hxk_eq : x k = Optimization.metricProj Ω
      (y (k - 1) + ((a2 - 1) / a1) • (y (k - 1) - y (k - 2))) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hk2_eq : (k - 1) - 1 = k - 2 := by omega
    have hstep := hs.2.2.2.2.2.1 (k - 1) (by omega)
    rwa [← hk_eq, hk2_eq] at hstep
  have hproj := norm_metricProj_sub_le
    (y (k - 1) + ((a2 - 1) / a1) • (y (k - 1) - y (k - 2))) hconvex_mem
  rw [← hxk_eq] at hproj
  have hscale : ‖a1 • x k - ((a1 - 1) • y (k - 1) + yStar)‖ =
      a1 * ‖x k - ((1 - a1⁻¹) • y (k - 1) + a1⁻¹ • yStar)‖ := by
    have hv : a1 • x k - ((a1 - 1) • y (k - 1) + yStar) =
        a1 • (x k - ((1 - a1⁻¹) • y (k - 1) + a1⁻¹ • yStar)) := by
      rw [smul_sub, smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ ha1_ne,
        one_smul]
    rw [hv, norm_smul, Real.norm_of_nonneg ha1_pos.le]
  have hrhs_scale : a1 * ‖y (k - 1) + ((a2 - 1) / a1) • (y (k - 1) - y (k - 2)) -
      ((1 - a1⁻¹) • y (k - 1) + a1⁻¹ • yStar)‖ =
      ‖a2 • (y (k - 1) - y (k - 2)) + y (k - 2) - yStar‖ := by
    have hv : a1 • (y (k - 1) + ((a2 - 1) / a1) • (y (k - 1) - y (k - 2)) -
        ((1 - a1⁻¹) • y (k - 1) + a1⁻¹ • yStar)) =
        a2 • (y (k - 1) - y (k - 2)) + y (k - 2) - yStar := by
      rw [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ ha1_ne, smul_add, smul_smul, smul_smul,
        mul_sub, mul_one, mul_inv_cancel₀ ha1_ne, one_smul]
      module
    rw [← hv, norm_smul, Real.norm_of_nonneg ha1_pos.le]
  have hnorm_le : ‖a1 • x k - ((a1 - 1) • y (k - 1) + yStar)‖ ≤
      ‖a2 • (y (k - 1) - y (k - 2)) + y (k - 2) - yStar‖ := by
    rw [hscale, ← hrhs_scale]
    exact mul_le_mul_of_nonneg_left hproj ha1_pos.le
  have hsq_le : ‖a1 • x k - ((a1 - 1) • y (k - 1) + yStar)‖ ^ 2 ≤
      ‖a2 • (y (k - 1) - y (k - 2)) + y (k - 2) - yStar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [halg, hrhs_eq]
  linarith

end TechnicalPreliminaries

end Papers.arxiv_2508_13302

end
