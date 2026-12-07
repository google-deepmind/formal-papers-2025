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

public import «Papers».arxiv_2508_13302.Examples

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact

/-!
# Printed Equation (34) Counterexample

Formalizes a 2-dimensional strictly nonconvex counterexample on `EuclideanSpace ℝ (Fin 2)`
refuting printed Equation (34) (`NonconvexFISTA_Ver6.tex:866–871`) at `n = 2` (`Icc 3 4`) with
squared momentum weights `a_1^2` and `a_3^2` (both with `\|y^{\ast\ast} - y_k\|^2` and with
`\|y^{\ast\ast} - x_k\|^2`), while confirming that the repaired inequality with linear weights
`a_1`, `a_3` and `\|y^{\ast\ast} - x_k\|^2` holds.

## Main declarations

* `Papers.arxiv_2508_13302.eq34_printed_counterexample`: 2-dimensional strictly nonconvex
  convergent mFISTA trajectory refuting printed Equation (34) at `n = 2` and confirming the
  repaired bound.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_13302

section Eq34Counterexample

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def ce1 (t : ℝ) : E1 := EuclideanSpace.single 0 t
private noncomputable def emb (z : E1) : E2 := EuclideanSpace.single 0 (z 0)

private lemma eq_ce1 (u : E1) : u = ce1 (u 0) := by ext i; fin_cases i; simp [ce1]

private lemma inner_e1 (a b : E1) : ⟪a, b⟫ = a 0 * b 0 := by
  conv_lhs => rw [eq_ce1 a, eq_ce1 b]
  simp [ce1, EuclideanSpace.inner_single_left]

private lemma norm_sq_e1 (u : E1) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e1, sq]

private lemma norm_ce1_sq (t : ℝ) : ‖ce1 t‖ ^ 2 = t ^ 2 := by rw [norm_sq_e1]; simp [ce1]

private lemma norm_ce1 (t : ℝ) : ‖ce1 t‖ = |t| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 (by rw [norm_ce1_sq, sq_abs])

private lemma ce1_add (s t : ℝ) : ce1 (s + t) = ce1 s + ce1 t := by
  ext i; fin_cases i; simp [ce1]

private lemma ce1_sub (s t : ℝ) : ce1 (s - t) = ce1 s - ce1 t := by
  ext i; fin_cases i; simp [ce1]

private lemma ce1_smul (c t : ℝ) : c • ce1 t = ce1 (c * t) := by
  ext i; fin_cases i; simp [ce1]

private lemma emb_add (a b : E1) : emb (a + b) = emb a + emb b := by
  ext i; fin_cases i <;> simp [emb]

private lemma emb_sub (a b : E1) : emb (a - b) = emb a - emb b := by
  ext i; fin_cases i <;> simp [emb]

private lemma emb_smul (c : ℝ) (a : E1) : emb (c • a) = c • emb a := by
  ext i; fin_cases i <;> simp [emb]

private lemma inner_e2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_e2 (u : E2) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e2]; ring

private lemma norm_emb (z : E1) : ‖emb z‖ = ‖z‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_e2, norm_sq_e1]; simp [emb]

private lemma continuous_emb : Continuous emb := by
  have h : emb = fun z : E1 ↦ (z 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext z i; fin_cases i <;> simp [emb]
  rw [h]; exact ((EuclideanSpace.proj (0 : Fin 1)).continuous).smul continuous_const

private noncomputable def f2 (y : E2) : ℝ :=
  (1 / 2 : ℝ) * (y 0) ^ 2 - (1 / 2 : ℝ) * (y 1) ^ 2

private lemma single_e2 (i j : Fin 2) (a : ℝ) :
    (EuclideanSpace.single i a : E2) j = if j = i then a else 0 := by
  fin_cases i <;> fin_cases j <;> simp

private lemma hasFDerivAt_f2 (y : E2) :
    HasFDerivAt f2
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (y 0) -
        EuclideanSpace.single (1 : Fin 2) (y 1))) y := by
  have hcoord : ∀ i : Fin 2, HasFDerivAt (fun x : E2 ↦ x i)
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) y := fun i ↦ by
    have hc : (fun x : E2 ↦ x i) = innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
      ext x; simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
    rw [hc]; exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
  refine (((hcoord 0).pow 2).const_mul (1 / 2 : ℝ) |>.sub
    (((hcoord 1).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.add_one_sub_one, pow_one, inner_sub_left, EuclideanSpace.inner_single_left,
    starRingEnd_apply, star_trivial]
  ring

private lemma differentiable_f2 : Differentiable ℝ f2 := fun y ↦ (hasFDerivAt_f2 y).differentiableAt

private lemma gradient_f2 (y : E2) :
    gradient f2 y =
      EuclideanSpace.single (0 : Fin 2) (y 0) - EuclideanSpace.single (1 : Fin 2) (y 1) :=
  ((hasGradientAt_iff_hasFDerivAt).2 (hasFDerivAt_f2 y)).gradient

private lemma norm_gradient_f2_sub (u₁ u₂ : E2) :
    ‖gradient f2 u₁ - gradient f2 u₂‖ ≤ 1 * ‖u₁ - u₂‖ := by
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_e2, norm_sq_e2, gradient_f2, gradient_f2]
  simp only [PiLp.sub_apply, Fin.isValue, single_e2, ↓reduceIte, Fin.reduceEq]
  linarith [show (u₁ 0 - 0 - (u₂ 0 - 0)) ^ 2 + (0 - u₁ 1 - (0 - u₂ 1)) ^ 2 =
    (u₁ 0 - u₂ 0) ^ 2 + (u₁ 1 - u₂ 1) ^ 2 by ring]

private lemma sub_linearization_f2 (u₁ u₂ : E2) :
    f2 u₁ - linearization f2 u₁ u₂ =
      (1 / 2 : ℝ) * (u₁ 0 - u₂ 0) ^ 2 - (1 / 2 : ℝ) * (u₁ 1 - u₂ 1) ^ 2 := by
  rw [linearization_def, gradient_f2, inner_e2]
  simp only [f2, PiLp.sub_apply, Fin.isValue, single_e2, ↓reduceIte, Fin.reduceEq]; ring

private lemma isSmoothCompositeProblem_indicator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ}
    (hf : ∀ u ∈ Metric.closedBall (0 : E) 2, DifferentiableAt ℝ f u)
    (hlip : ∀ u₁ u₂ : E, ‖gradient f u₁ - gradient f u₂‖ ≤ 1 * ‖u₁ - u₂‖) :
    IsSmoothCompositeProblem f (Optimization.erealIndicator (Metric.closedBall (0 : E) 2))
      (Metric.closedBall (0 : E) 2) 1 2 := by
  let Ω : Set E := Metric.closedBall 0 2
  have hdom : {y : E | Optimization.erealIndicator Ω y ≠ ⊤} = Ω := by ext y; simp
  refine ⟨Metric.isClosed_closedBall, convex_closedBall 0 2, hf, zero_le_one,
    fun u₁ _ u₂ _ ↦ hlip u₁ u₂,
    TauCeti.isProper_iff.2 ⟨Optimization.erealIndicator_ne_bot Ω, 0, by simp⟩, ?_, ?_,
    by rw [hdom]; exact Metric.isClosed_closedBall, by rw [hdom], by norm_num, ?_⟩
  · intro x b hb; dsimp only at hb ⊢
    by_cases hx : x ∈ Ω
    · rw [Optimization.erealIndicator_of_mem hx] at hb
      refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ Ω
      · rwa [Optimization.erealIndicator_of_mem hy]
      · rw [Optimization.erealIndicator_of_notMem hy]; exact lt_of_lt_of_le hb le_top
    · filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      rw [Optimization.erealIndicator_of_notMem hy]; exact lt_of_lt_of_le hb le_top
  · intro p hp q hq a b ha hb hab; simp only [mem_ofPred_eq] at hp hq ⊢
    have hmem : ∀ r : E × ℝ, Optimization.erealIndicator Ω r.1 ≤ r.2 → r.1 ∈ Ω ∧ 0 ≤ r.2 :=
      fun r hr ↦ by
        have hr1 : r.1 ∈ Ω := by
          by_contra hnot; rw [Optimization.erealIndicator_of_notMem hnot, top_le_iff] at hr
          exact EReal.coe_ne_top _ hr
        rw [Optimization.erealIndicator_of_mem hr1, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hr
        exact ⟨hr1, hr⟩
    have hm := Optimization.erealIndicator_of_mem
      (convex_closedBall (0 : E) 2 (hmem p hp).1 (hmem q hq).1 ha hb hab)
    change Optimization.erealIndicator Ω (a • p.1 + b • q.1) ≤ ↑(a * p.2 + b * q.2)
    rw [hm, ← EReal.coe_zero, EReal.coe_le_coe_iff]; nlinarith [(hmem p hp).2, (hmem q hq).2]
  · intro y hy; rwa [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not, Metric.mem_closedBall,
      dist_zero_right] at hy

private lemma lowerCurvatureModulus_f2 :
    lowerCurvatureModulus f2 (Metric.closedBall (0 : E2) 2) = 1 := by
  apply le_antisymm
  · refine csInf_le (bddBelow_lowerCurvatureSet _ _) ⟨zero_le_one, fun u₁ _ u₂ _ ↦ ?_⟩
    rw [sub_linearization_f2, norm_sq_e2]; simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (u₁ 0 - u₂ 0), sq_nonneg (u₁ 1 - u₂ 1)]
  · have hmem := lowerCurvatureModulus_mem (convex_closedBall (0 : E2) 2)
      (fun u _ ↦ differentiable_f2 u) zero_le_one (fun u₁ _ u₂ _ ↦ norm_gradient_f2_sub u₁ u₂)
    let e₁ : E2 := EuclideanSpace.single 1 1
    have he₁_norm : ‖e₁‖ ^ 2 = 1 := by rw [norm_sq_e2]; simp [e₁]
    have he₁_mem : e₁ ∈ Metric.closedBall (0 : E2) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg e₁]
    have hspec := hmem.2 e₁ he₁_mem 0 (Metric.mem_closedBall_self (by norm_num))
    rw [sub_linearization_f2, sub_zero, he₁_norm] at hspec
    simp only [e₁, single_e2, PiLp.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hspec
    linarith

private lemma hasFDerivAt_g1 (y : E1) :
    HasFDerivAt (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ y) y := by
  have hinner := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
  have hfn : (fun x : E1 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x : E1 ↦ (1 / 2 : ℝ) * ⟪id x, id x⟫ := by
    ext x; simp only [id_eq, real_inner_self_eq_norm_sq]
  rw [hfn]
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_comm v y]; ring

private lemma gradient_g1 (y : E1) :
    gradient (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y = y :=
  ((hasGradientAt_iff_hasFDerivAt).2 (hasFDerivAt_g1 y)).gradient

private lemma hp_g1 :
    IsSmoothCompositeProblem (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (Optimization.erealIndicator (Metric.closedBall (0 : E1) 2))
      (Metric.closedBall (0 : E1) 2) 1 2 :=
  isSmoothCompositeProblem_indicator (fun y _ ↦ (hasFDerivAt_g1 y).differentiableAt)
    (fun u₁ u₂ ↦ by rw [gradient_g1, gradient_g1, one_mul])

private lemma convexOn_g1 :
    ConvexOn ℝ (Metric.closedBall (0 : E1) 2) (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  refine ⟨convex_closedBall (0 : E1) 2, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hab1 : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        (1 - (a + b)) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) + a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    rw [hab, sub_self, zero_mul, zero_add] at hid; linarith
  simp only [smul_eq_mul]; linarith

private lemma ce1_coord_mem_ball {z : E2} (hz : z ∈ Metric.closedBall (0 : E2) 2) :
    ce1 (z 0) ∈ Metric.closedBall (0 : E1) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
  have hsq : ‖ce1 (z 0)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_ce1_sq, norm_sq_e2]; nlinarith [sq_nonneg (z 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    (hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hz 2))

private lemma metricProj_emb (w : E1) :
    Optimization.metricProj (Metric.closedBall (0 : E2) 2) (emb w) =
      emb (Optimization.metricProj (Metric.closedBall (0 : E1) 2) w) := by
  let p₁ : E1 := Optimization.metricProj (Metric.closedBall 0 2) w
  have hp₁ := (Optimization.eq_metricProj_iff ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    Metric.isClosed_closedBall (convex_closedBall 0 2)).1
    (rfl : p₁ = Optimization.metricProj (Metric.closedBall 0 2) w)
  refine ((Optimization.eq_metricProj_iff ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    Metric.isClosed_closedBall (convex_closedBall 0 2)).2 ⟨?_, ?_⟩).symm
  · have hp₁_norm : ‖p₁‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp₁.1
    rw [Metric.mem_closedBall, dist_zero_right, norm_emb]; exact hp₁_norm
  · intro z hz; have hproj₁ := hp₁.2 (ce1 (z 0)) (ce1_coord_mem_ball hz)
    rwa [show ⟪emb w - emb p₁, z - emb p₁⟫ = ⟪w - p₁, ce1 (z 0) - p₁⟫ from by
      rw [inner_e2, inner_e1]; simp [emb, ce1]]

private lemma isMFISTASeq_emb {y₁ x₁ v₁ : ℕ → E1} {Lseq₁ : ℕ → ℝ}
    (hs₁ : IsMFISTASeq (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (Optimization.erealIndicator (Metric.closedBall (0 : E1) 2))
      (Metric.closedBall (0 : E1) 2) 1 (ce1 1) y₁ x₁ v₁ Lseq₁) :
    IsMFISTASeq f2 (Optimization.erealIndicator (Metric.closedBall (0 : E2) 2))
      (Metric.closedBall (0 : E2) 2) 1 (EuclideanSpace.single 0 1)
      (fun k ↦ emb (y₁ k)) (fun k ↦ emb (x₁ k)) (fun k ↦ emb (v₁ k)) Lseq₁ := by
  let g₁ : E1 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let Ω₁ : Set E1 := Metric.closedBall 0 2
  let Ω₂ : Set E2 := Metric.closedBall 0 2
  have hf2_emb : ∀ u : E1, f2 (emb u) = g₁ u := fun u ↦ by
    simp only [f2, g₁, norm_sq_e1]; simp [emb]
  have hgrad2_emb : ∀ u : E1, gradient f2 (emb u) = emb (gradient g₁ u) := fun u ↦ by
    rw [gradient_f2, gradient_g1]; ext i; fin_cases i <;> simp [emb]
  refine ⟨?_, ?_, hs₁.2.2.1, ?_, ?_, ?_, ?_⟩
  · change emb (y₁ 0) = EuclideanSpace.single 0 1; rw [hs₁.1]; rfl
  · change emb (x₁ 1) = EuclideanSpace.single 0 1; rw [hs₁.2.1]; rfl
  · intro k hk; have hk_spec := hs₁.2.2.2.1 k hk
    have hyk_mem : y₁ k ∈ Ω₁ := by
      have h := hk_spec.1; rwa [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not] at h
    have hyk_emb_mem : emb (y₁ k) ∈ Ω₂ := by
      have hnorm : ‖y₁ k‖ ≤ 2 := by simpa [Ω₁, Metric.mem_closedBall, dist_zero_right] using hyk_mem
      rw [Metric.mem_closedBall, dist_zero_right, norm_emb]; exact hnorm
    refine ⟨by simp [Ω₂, hyk_emb_mem], fun z hz ↦ ?_⟩
    have hz_mem : z ∈ Ω₂ := by rwa [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not] at hz
    let z₁ : E1 := ce1 (z 0)
    have hz₁_mem : z₁ ∈ Ω₁ := ce1_coord_mem_ball hz_mem
    have hopt₁ := hk_spec.2 z₁ (by simp [Ω₁, hz₁_mem])
    dsimp only
    simp only [perturbedQuadLinearization_def, perturbedQuad_def, perturbedQuadGrad_def] at hopt₁ ⊢
    rw [Optimization.erealIndicator_of_mem hyk_mem,
      Optimization.erealIndicator_of_mem hz₁_mem] at hopt₁
    rw [Optimization.erealIndicator_of_mem hyk_emb_mem,
      Optimization.erealIndicator_of_mem hz_mem, hf2_emb, hgrad2_emb, ← emb_sub, ← emb_smul,
      ← emb_add, norm_emb]
    have hinner_y : ⟪emb (gradient g₁ (x₁ k) + Lseq₁ k • (x₁ k - y₁ (k - 1))),
        emb (y₁ k) - emb (x₁ k)⟫ =
        ⟪gradient g₁ (x₁ k) + Lseq₁ k • (x₁ k - y₁ (k - 1)), y₁ k - x₁ k⟫ := by
      rw [inner_e2, inner_e1]; simp [emb]
    have hinner_z : ⟪emb (gradient g₁ (x₁ k) + Lseq₁ k • (x₁ k - y₁ (k - 1))),
        z - emb (x₁ k)⟫ =
        ⟪gradient g₁ (x₁ k) + Lseq₁ k • (x₁ k - y₁ (k - 1)), z₁ - x₁ k⟫ := by
      rw [inner_e2, inner_e1]; simp [emb, z₁, ce1]
    have hnorm_y : ‖emb (y₁ k) - emb (x₁ k)‖ ^ 2 = ‖y₁ k - x₁ k‖ ^ 2 := by
      rw [← emb_sub, norm_emb]
    have hnorm_z : ‖z₁ - x₁ k‖ ^ 2 ≤ ‖z - emb (x₁ k)‖ ^ 2 := by
      rw [norm_sq_e1, norm_sq_e2]; simp [z₁, ce1, emb]; nlinarith [sq_nonneg (z 1)]
    rw [hinner_y, hinner_z, hnorm_y]; linarith
  · intro k hk; dsimp only
    rw [hs₁.2.2.2.2.1 k hk]
    simp only [g₁, hgrad2_emb, emb_add, emb_sub, emb_smul]
  · intro k hk; dsimp only
    rw [hs₁.2.2.2.2.2.1 k hk, ← emb_sub, ← emb_smul, ← emb_add, metricProj_emb]
  · intro k hk; dsimp only
    rw [hs₁.2.2.2.2.2.2 k hk]; congr 1
    simp only [adaptiveCurvatureRatio_def, linearization_def, ← emb_sub, norm_emb, hf2_emb,
      hgrad2_emb]
    rw [show ⟪emb (gradient g₁ (x₁ (k + 1))), emb (y₁ k - x₁ (k + 1))⟫ =
      ⟪gradient g₁ (x₁ (k + 1)), y₁ k - x₁ (k + 1)⟫ from by rw [inner_e2, inner_e1]; simp [emb]]

private lemma g1_step2_eq_three_quarter {x w : E1}
    (hopt : ⟪x, w - x⟫ + 2 * (1 : ℝ) * ‖w - x‖ ^ 2 ≤
      ⟪x, (3 / 4 : ℝ) • x - x⟫ + 2 * (1 : ℝ) * ‖(3 / 4 : ℝ) • x - x‖ ^ 2) :
    w = (3 / 4 : ℝ) • x := by
  have hid : ∀ u : E1, ⟪x, u - x⟫ + 2 * (1 : ℝ) * ‖u - x‖ ^ 2 =
      2 * (u 0 - (3 / 4 : ℝ) * x 0) ^ 2 - (1 / 8 : ℝ) * (x 0) ^ 2 := fun u ↦ by
    rw [inner_e1, norm_sq_e1]; simp only [PiLp.sub_apply]; ring
  rw [hid w, hid ((3 / 4 : ℝ) • x)] at hopt
  simp only [PiLp.smul_apply, smul_eq_mul, sub_self, zero_pow two_ne_zero, mul_zero,
    zero_sub] at hopt
  have h0 : w 0 = (3 / 4 : ℝ) * x 0 := by
    have hsq : (w 0 - (3 / 4 : ℝ) * x 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (w 0 - (3 / 4 : ℝ) * x 0)]
    linarith [sq_eq_zero_iff.1 hsq]
  ext i; fin_cases i; simp [h0]

private lemma nesterovWeight_bounds :
    (1.618 : ℝ) ≤ TauCeti.nesterovWeight 1 ∧ TauCeti.nesterovWeight 1 ≤ 1.6181 ∧
      (2.193 : ℝ) ≤ TauCeti.nesterovWeight 2 ∧ TauCeti.nesterovWeight 2 ≤ 2.1936 ∧
      (2.749 : ℝ) ≤ TauCeti.nesterovWeight 3 ∧ TauCeti.nesterovWeight 3 ≤ 2.75 := by
  have h0 := TauCeti.nesterovWeight_zero
  have h1_ge := TauCeti.one_le_nesterovWeight 1
  have h2_ge := TauCeti.one_le_nesterovWeight 2
  have h3_ge := TauCeti.one_le_nesterovWeight 3
  have h1_sq : TauCeti.nesterovWeight 1 ^ 2 - TauCeti.nesterovWeight 1 = 1 := by
    simpa [h0] using TauCeti.nesterovWeight_sq_sub 0
  have h2_sq : TauCeti.nesterovWeight 2 ^ 2 - TauCeti.nesterovWeight 2 =
      TauCeti.nesterovWeight 1 ^ 2 := TauCeti.nesterovWeight_sq_sub 1
  have h3_sq : TauCeti.nesterovWeight 3 ^ 2 - TauCeti.nesterovWeight 3 =
      TauCeti.nesterovWeight 2 ^ 2 := TauCeti.nesterovWeight_sq_sub 2
  have ha1_lo : (1.618 : ℝ) ≤ TauCeti.nesterovWeight 1 := by nlinarith
  have ha1_hi : TauCeti.nesterovWeight 1 ≤ 1.6181 := by nlinarith
  have ha1_sq_lo : (2.618 : ℝ) ≤ TauCeti.nesterovWeight 1 ^ 2 := by linarith
  have ha1_sq_hi : TauCeti.nesterovWeight 1 ^ 2 ≤ 2.6181 := by linarith
  have ha2_lo : (2.193 : ℝ) ≤ TauCeti.nesterovWeight 2 := by nlinarith
  have ha2_hi : TauCeti.nesterovWeight 2 ≤ 2.1936 := by nlinarith
  have ha2_sq_lo : (4.8092 : ℝ) ≤ TauCeti.nesterovWeight 2 ^ 2 := by nlinarith
  have ha2_sq_hi : TauCeti.nesterovWeight 2 ^ 2 ≤ 4.812 := by nlinarith
  have ha3_lo : (2.749 : ℝ) ≤ TauCeti.nesterovWeight 3 := by nlinarith
  have ha3_hi : TauCeti.nesterovWeight 3 ≤ 2.75 := by nlinarith
  exact ⟨ha1_lo, ha1_hi, ha2_lo, ha2_hi, ha3_lo, ha3_hi⟩

private lemma g1_tendsto_zero {y₁ x₁ v₁ : ℕ → E1} {Lseq₁ : ℕ → ℝ}
    (hs₁ : IsMFISTASeq (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (Optimization.erealIndicator (Metric.closedBall (0 : E1) 2))
      (Metric.closedBall (0 : E1) 2) 1 (ce1 1) y₁ x₁ v₁ Lseq₁) :
    Tendsto y₁ atTop (𝓝 (0 : E1)) := by
  let Ω₁ : Set E1 := Metric.closedBall 0 2
  let g₁ : E1 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let h₁ : E1 → EReal := Optimization.erealIndicator Ω₁
  have h0₁_mem : (0 : E1) ∈ Ω₁ := Metric.mem_closedBall_self (by norm_num)
  have hy₀₁_dom : h₁ (ce1 1) ≠ ⊤ := by
    simp [h₁, Ω₁, Metric.mem_closedBall, dist_zero_right, norm_ce1]
  have h0₁_dom : h₁ (0 : E1) ≠ ⊤ := by simp [h₁, h0₁_mem]
  have hmin₁ : ∀ z : E1, h₁ z ≠ ⊤ →
      TauCeti.compositeObj g₁ h₁ 0 ≤ TauCeti.compositeObj g₁ h₁ z := fun z hz ↦ by
    have hz_mem : z ∈ Ω₁ := by rwa [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not] at hz
    rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]; dsimp only [h₁]
    rw [Optimization.erealIndicator_of_mem h0₁_mem, Optimization.erealIndicator_of_mem hz_mem]
    simp only [g₁, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.toReal_zero,
      add_zero]; positivity
  have hobj0 : TauCeti.compositeObj g₁ h₁ 0 = 0 := by
    rw [TauCeti.compositeObj_def]; dsimp only [h₁]
    rw [Optimization.erealIndicator_of_mem h0₁_mem]; simp [g₁]
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  set B := 16 * (TauCeti.compositeObj g₁ h₁ (ce1 1) +
    2 * (1 : ℝ) * ‖(y₁ 1 - y₁ 0) + y₁ 0‖ ^ 2)
  have hB_nonneg : 0 ≤ B := by
    have := sub_nonneg.2 (hmin₁ (ce1 1) hy₀₁_dom); rw [hobj0, sub_zero] at this; positivity
  refine squeeze_zero' (g := fun n : ℕ ↦ Real.sqrt (2 * B) / (n : ℝ))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hrate := convex_objective_gap_rate hs₁ hp_g1 hy₀₁_dom convexOn_g1 h0₁_dom hmin₁ hn
  have hyn_mem : y₁ n ∈ Ω₁ := by
    have h := hs₁.y_mem_dom hy₀₁_dom n; rwa [ne_eq, Optimization.erealIndicator_eq_top_iff,
      not_not] at h
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def,
    Optimization.erealIndicator_of_mem hyn_mem, Optimization.erealIndicator_of_mem h0₁_mem] at hrate
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero, EReal.toReal_zero, add_zero,
    sub_zero] at hrate
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hsq : ‖y₁ n‖ ^ 2 ≤ (Real.sqrt (2 * B) / (n : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hrate
    dsimp only [B, g₁, h₁, Ω₁]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

private lemma g1_traj_coords {y₁ x₁ v₁ : ℕ → E1} {Lseq₁ : ℕ → ℝ}
    (hs₁ : IsMFISTASeq (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (Optimization.erealIndicator (Metric.closedBall (0 : E1) 2))
      (Metric.closedBall (0 : E1) 2) 1 (ce1 1) y₁ x₁ v₁ Lseq₁) :
    ∃ x3s y3s x4s y4s : ℝ, (∀ k : ℕ, 1 ≤ k → Lseq₁ k = 0) ∧
      y₁ 1 = ce1 (3 / 4) ∧ y₁ 2 = ce1 (9 / 16) ∧
      x₁ 3 = ce1 x3s ∧ y₁ 3 = ce1 y3s ∧ x₁ 4 = ce1 x4s ∧ y₁ 4 = ce1 y4s ∧
      (0.509 : ℝ) ≤ x3s ∧ x3s ≤ 0.51 ∧ (0.381 : ℝ) ≤ y3s ∧ y3s ≤ 0.383 ∧
      (0.302 : ℝ) ≤ x4s ∧ x4s ≤ 0.306 ∧ (0.226 : ℝ) ≤ y4s ∧ y4s ≤ 0.23 := by
  let Ω₁ : Set E1 := Metric.closedBall 0 2
  have hy₀₁_dom : Optimization.erealIndicator Ω₁ (ce1 1) ≠ ⊤ := by
    simp [Ω₁, Metric.mem_closedBall, dist_zero_right, norm_ce1]
  have hLseq₁_zero : ∀ k : ℕ, 1 ≤ k → Lseq₁ k = 0 :=
    fun k hk ↦ hs₁.Lseq_eq_zero_of_convexOn hp_g1 hy₀₁_dom convexOn_g1 hk
  have hstep2 : ∀ k : ℕ, 1 ≤ k → ‖x₁ k‖ ≤ 1 → y₁ k = (3 / 4 : ℝ) • x₁ k := fun k hk hxk ↦ by
    have hcand : (3 / 4 : ℝ) • x₁ k ∈ Ω₁ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by norm_num)]; linarith
    have hyk : y₁ k ∈ Ω₁ := by
      have h := (hs₁.2.2.2.1 k hk).1; rwa [ne_eq, Optimization.erealIndicator_eq_top_iff,
        not_not] at h
    have hopt := (hs₁.2.2.2.1 k hk).2 ((3 / 4 : ℝ) • x₁ k) (by simp [Ω₁, hcand])
    simp only [hLseq₁_zero k hk, perturbedQuadLinearization_def, perturbedQuad_def,
      perturbedQuadGrad_def, zero_div, zero_mul, add_zero, zero_smul, gradient_g1] at hopt
    rw [Optimization.erealIndicator_of_mem hyk, Optimization.erealIndicator_of_mem hcand] at hopt
    exact g1_step2_eq_three_quarter (by linarith)
  have hx1 : x₁ 1 = ce1 1 := hs₁.2.1
  have hy1 : y₁ 1 = ce1 (3 / 4) := by
    rw [hstep2 1 le_rfl (by rw [hx1, norm_ce1]; norm_num), hx1, ce1_smul]; norm_num
  have hx2 : x₁ 2 = ce1 (3 / 4) := by
    have hstep := hs₁.2.2.2.2.2.1 1 le_rfl
    simp only [Nat.reduceAdd, Nat.sub_self, TauCeti.nesterovWeight_zero, sub_self, zero_div,
      zero_smul, add_zero, hy1] at hstep
    have hmem : ce1 (3 / 4) ∈ Ω₁ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_ce1]; norm_num
    rwa [Optimization.metricProj_eq_self hmem] at hstep
  have hy2 : y₁ 2 = ce1 (9 / 16) := by
    rw [hstep2 2 (by omega) (by rw [hx2, norm_ce1]; norm_num), hx2, ce1_smul]; norm_num
  obtain ⟨ha1_lo, ha1_hi, ha2_lo, ha2_hi, ha3_lo, ha3_hi⟩ := nesterovWeight_bounds
  set c2 := (TauCeti.nesterovWeight 1 - 1) / TauCeti.nesterovWeight 2
  have hc2_lo : (0.281 : ℝ) ≤ c2 := (le_div_iff₀ (by linarith)).2 (by nlinarith)
  have hc2_hi : c2 ≤ 0.282 := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  set x3s := (9 / 16 : ℝ) - (3 / 16 : ℝ) * c2
  have hx3_lo : (0.509 : ℝ) ≤ x3s := by dsimp [x3s]; linarith
  have hx3_hi : x3s ≤ 0.51 := by dsimp [x3s]; linarith
  have hx3 : x₁ 3 = ce1 x3s := by
    have hstep := hs₁.2.2.2.2.2.1 2 (by omega)
    have hrew : y₁ 2 + c2 • (y₁ 2 - y₁ 1) = ce1 x3s := by
      rw [hy2, hy1, ← ce1_sub, ce1_smul, ← ce1_add]; congr 1; dsimp [x3s]; ring
    have hmem : ce1 x3s ∈ Ω₁ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_ce1, abs_of_nonneg (by linarith)]; linarith
    simp only [Nat.reduceAdd, Nat.reduceSubDiff] at hstep
    change x₁ 3 = Optimization.metricProj Ω₁ (y₁ 2 + c2 • (y₁ 2 - y₁ 1)) at hstep
    rwa [hrew, Optimization.metricProj_eq_self hmem] at hstep
  set y3s := (3 / 4 : ℝ) * x3s
  have hy3_lo : (0.381 : ℝ) ≤ y3s := by dsimp [y3s]; linarith
  have hy3_hi : y3s ≤ 0.383 := by dsimp [y3s]; linarith
  have hy3 : y₁ 3 = ce1 y3s := by
    rw [hstep2 3 (by omega) (by rw [hx3, norm_ce1, abs_of_nonneg (by linarith)]; linarith), hx3,
      ce1_smul]
  set c3 := (TauCeti.nesterovWeight 2 - 1) / TauCeti.nesterovWeight 3
  have hc3_lo : (0.433 : ℝ) ≤ c3 := (le_div_iff₀ (by linarith)).2 (by nlinarith)
  have hc3_hi : c3 ≤ 0.435 := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  set x4s := y3s + c3 * (y3s - 9 / 16)
  have hx4_lo : (0.302 : ℝ) ≤ x4s := by
    have : (0.435 : ℝ) * (y3s - 9 / 16) ≤ c3 * (y3s - 9 / 16) := by nlinarith
    dsimp [x4s]; linarith
  have hx4_hi : x4s ≤ 0.306 := by
    have : c3 * (y3s - 9 / 16) ≤ (0.433 : ℝ) * (y3s - 9 / 16) := by nlinarith
    dsimp [x4s]; linarith
  have hx4 : x₁ 4 = ce1 x4s := by
    have hstep := hs₁.2.2.2.2.2.1 3 (by omega)
    have hrew : y₁ 3 + c3 • (y₁ 3 - y₁ 2) = ce1 x4s := by
      rw [hy3, hy2, ← ce1_sub, ce1_smul, ← ce1_add]
    have hmem : ce1 x4s ∈ Ω₁ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_ce1, abs_of_nonneg (by linarith)]; linarith
    simp only [Nat.reduceAdd, Nat.reduceSubDiff] at hstep
    change x₁ 4 = Optimization.metricProj Ω₁ (y₁ 3 + c3 • (y₁ 3 - y₁ 2)) at hstep
    rwa [hrew, Optimization.metricProj_eq_self hmem] at hstep
  set y4s := (3 / 4 : ℝ) * x4s
  have hy4_lo : (0.226 : ℝ) ≤ y4s := by dsimp [y4s]; linarith
  have hy4_hi : y4s ≤ 0.23 := by dsimp [y4s]; linarith
  have hy4 : y₁ 4 = ce1 y4s := by
    rw [hstep2 4 (by omega) (by rw [hx4, norm_ce1, abs_of_nonneg (by linarith)]; linarith), hx4,
      ce1_smul]
  exact ⟨x3s, y3s, x4s, y4s, hLseq₁_zero, hy1, hy2, hx3, hy3, hx4, hy4,
    hx3_lo, hx3_hi, hy3_lo, hy3_hi, hx4_lo, hx4_hi, hy4_lo, hy4_hi⟩

private lemma eq34_rhs_arith {x3s y3s x4s y4s : ℝ}
    (hx3_lo : (0.509 : ℝ) ≤ x3s) (hx3_hi : x3s ≤ 0.51)
    (hy3_lo : (0.381 : ℝ) ≤ y3s)
    (hx4_lo : (0.302 : ℝ) ≤ x4s) (hx4_hi : x4s ≤ 0.306)
    (hy4_lo : (0.226 : ℝ) ≤ y4s) (hy4_hi : y4s ≤ 0.23) :
    let a1 := TauCeti.nesterovWeight 1; let a2 := TauCeti.nesterovWeight 2
    let a3 := TauCeti.nesterovWeight 3
    a1 ^ 2 * ((1 / 2 : ℝ) * (9 / 16 : ℝ) ^ 2) - a3 ^ 2 * ((1 / 2 : ℝ) * y4s ^ 2) +
      2 * 1 * (((3 / 4 : ℝ) - (3 / 16 : ℝ) * a1 ^ 2) ^ 2 - (a3 ^ 2 * (y4s - y3s) + y3s) ^ 2) +
      (1 / 2 : ℝ) * (a2 * x3s ^ 2 + a3 * x4s ^ 2) < 0 := by
  intro a1 a2 a3
  obtain ⟨ha1_lo, ha1_hi, ha2_lo, ha2_hi, ha3_lo, ha3_hi⟩ := nesterovWeight_bounds
  have hx3_nonneg : 0 ≤ x3s := by linarith
  have hx4_nonneg : 0 ≤ x4s := by linarith
  have ha1_sq_lo : (2.617 : ℝ) ≤ a1 ^ 2 := by nlinarith
  have ha1_sq_hi : a1 ^ 2 ≤ (2.619 : ℝ) := by nlinarith
  have ha3_sq_lo : (7.55 : ℝ) ≤ a3 ^ 2 := by nlinarith
  have ha3_sq_hi : a3 ^ 2 ≤ (7.57 : ℝ) := by nlinarith
  have hmom3_bd : a3 ^ 2 * (y4s - y3s) + y3s ≤ (-0.757 : ℝ) := by
    have hdiff : y4s - y3s ≤ (-0.151 : ℝ) := by linarith
    have hmul : a3 ^ 2 * (y4s - y3s) ≤ 7.55 * (y4s - y3s) :=
      mul_le_mul_of_nonpos_right ha3_sq_lo (by linarith)
    linarith
  have hmom3_sq : (0.573 : ℝ) ≤ (a3 ^ 2 * (y4s - y3s) + y3s) ^ 2 := by nlinarith
  have hmom1_sq : ((3 / 4 : ℝ) - (3 / 16 : ℝ) * a1 ^ 2) ^ 2 ≤ (0.068 : ℝ) := by nlinarith
  have ht1 : a1 ^ 2 * ((1 / 2 : ℝ) * (9 / 16 : ℝ) ^ 2) ≤ (0.415 : ℝ) := by nlinarith
  have ht2 : (0.192 : ℝ) ≤ a3 ^ 2 * ((1 / 2 : ℝ) * y4s ^ 2) := by
    have hy4_sq : (0.051 : ℝ) ≤ y4s ^ 2 := by nlinarith
    have hmul : 7.55 * ((1 / 2 : ℝ) * 0.051) ≤ a3 ^ 2 * ((1 / 2 : ℝ) * y4s ^ 2) :=
      mul_le_mul ha3_sq_lo (by linarith) (by norm_num) (by linarith)
    linarith
  have ht4 : (1 / 2 : ℝ) * (a2 * x3s ^ 2 + a3 * x4s ^ 2) ≤ (0.42 : ℝ) := by
    have h1 : x3s ^ 2 ≤ (0.2601 : ℝ) := by nlinarith
    have h2 : x4s ^ 2 ≤ (0.094 : ℝ) := by nlinarith
    have hm1 : a2 * x3s ^ 2 ≤ 2.1936 * 0.2601 :=
      mul_le_mul ha2_hi h1 (sq_nonneg _) (by norm_num)
    have hm2 : a3 * x4s ^ 2 ≤ 2.75 * 0.094 :=
      mul_le_mul ha3_hi h2 (sq_nonneg _) (by norm_num)
    linarith
  linarith

private lemma eq34_printed_refutation {y₁ x₁ v₁ : ℕ → E1} {Lseq₁ : ℕ → ℝ}
    (hs₁ : IsMFISTASeq (fun z : E1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (Optimization.erealIndicator (Metric.closedBall (0 : E1) 2))
      (Metric.closedBall (0 : E1) 2) 1 (ce1 1) y₁ x₁ v₁ Lseq₁)
    (z : ℕ → E2) (hz3 : ‖0 - z 3‖ ^ 2 ≤ ‖0 - emb (x₁ 3)‖ ^ 2)
    (hz4 : ‖0 - z 4‖ ^ 2 ≤ ‖0 - emb (x₁ 4)‖ ^ 2) :
    let Ω : Set E2 := Metric.closedBall 0 2
    let h : E2 → EReal := Optimization.erealIndicator Ω
    let y : ℕ → E2 := fun k ↦ emb (y₁ k)
    let x : ℕ → E2 := fun k ↦ emb (x₁ k)
    ¬ ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
          Lseq₁ k * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
        1 * ∑ k ∈ Finset.Icc 3 4,
          TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤
        TauCeti.nesterovWeight 1 ^ 2 *
            (TauCeti.compositeObj f2 h (y 2) - TauCeti.compositeObj f2 h 0) -
          TauCeti.nesterovWeight 3 ^ 2 *
            (TauCeti.compositeObj f2 h (y 4) - TauCeti.compositeObj f2 h 0) +
          2 * 1 * (‖TauCeti.nesterovWeight 1 ^ 2 • (y 2 - y 1) + y 1 - 0‖ ^ 2 -
              ‖TauCeti.nesterovWeight 3 ^ 2 • (y 4 - y 3) + y 3 - 0‖ ^ 2) +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
            (lowerCurvatureModulus f2 Ω - Lseq₁ k) * TauCeti.nesterovWeight (k - 1) *
              ‖0 - z k‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
            Lseq₁ k * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - 0‖ ^ 2) := by
  intro Ω h y x hle
  obtain ⟨x3s, y3s, x4s, y4s, hLseq₁_zero, hy1_eq, hy2_eq, hx3_eq, hy3_eq, hx4_eq, hy4_eq,
    hx3_lo, hx3_hi, hy3_lo, hy3_hi, hx4_lo, hx4_hi, hy4_lo, hy4_hi⟩ := g1_traj_coords hs₁
  have h0_mem : (0 : E2) ∈ Ω := Metric.mem_closedBall_self (by norm_num)
  have hobj_ce1 : ∀ t : ℝ, |t| ≤ 2 →
      TauCeti.compositeObj f2 h (emb (ce1 t)) - TauCeti.compositeObj f2 h 0 = (1 / 2 : ℝ) * t ^ 2 :=
    fun t ht ↦ by
      have hmem : emb (ce1 t) ∈ Ω := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_emb, norm_ce1]; exact ht
      rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]; dsimp only [h]
      rw [Optimization.erealIndicator_of_mem hmem, Optimization.erealIndicator_of_mem h0_mem]
      simp [f2, emb, ce1]
  have hobj2 : TauCeti.compositeObj f2 h (emb (y₁ 2)) - TauCeti.compositeObj f2 h 0 =
      (1 / 2 : ℝ) * (9 / 16 : ℝ) ^ 2 := by rw [hy2_eq]; exact hobj_ce1 (9 / 16) (by norm_num)
  have hobj4 : TauCeti.compositeObj f2 h (emb (y₁ 4)) - TauCeti.compositeObj f2 h 0 =
      (1 / 2 : ℝ) * y4s ^ 2 := by
    rw [hy4_eq]; exact hobj_ce1 y4s (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hmom1 : ‖TauCeti.nesterovWeight 1 ^ 2 • (emb (y₁ 2) - emb (y₁ 1)) + emb (y₁ 1)‖ ^ 2 =
      ((3 / 4 : ℝ) - (3 / 16 : ℝ) * TauCeti.nesterovWeight 1 ^ 2) ^ 2 := by
    have hv : TauCeti.nesterovWeight 1 ^ 2 • (emb (y₁ 2) - emb (y₁ 1)) + emb (y₁ 1) =
        emb (ce1 ((3 / 4 : ℝ) - (3 / 16 : ℝ) * TauCeti.nesterovWeight 1 ^ 2)) := by
      rw [hy2_eq, hy1_eq, ← emb_sub, ← emb_smul, ← emb_add, ← ce1_sub,
        ce1_smul, ← ce1_add]; congr 2; ring
    rw [hv, norm_emb, norm_ce1_sq]
  have hmom3 : ‖TauCeti.nesterovWeight 3 ^ 2 • (emb (y₁ 4) - emb (y₁ 3)) + emb (y₁ 3)‖ ^ 2 =
      (TauCeti.nesterovWeight 3 ^ 2 * (y4s - y3s) + y3s) ^ 2 := by
    have hv : TauCeti.nesterovWeight 3 ^ 2 • (emb (y₁ 4) - emb (y₁ 3)) + emb (y₁ 3) =
        emb (ce1 (TauCeti.nesterovWeight 3 ^ 2 * (y4s - y3s) + y3s)) := by
      rw [hy4_eq, hy3_eq, ← emb_sub, ← emb_smul, ← emb_add, ← ce1_sub,
        ce1_smul, ← ce1_add]
    rw [hv, norm_emb, norm_ce1_sq]
  have hx3_norm : ‖(0 : E2) - emb (x₁ 3)‖ ^ 2 = x3s ^ 2 := by
    rw [zero_sub, norm_neg, hx3_eq, norm_emb, norm_ce1_sq]
  have hx4_norm : ‖(0 : E2) - emb (x₁ 4)‖ ^ 2 = x4s ^ 2 := by
    rw [zero_sub, norm_neg, hx4_eq, norm_emb, norm_ce1_sq]
  have hIcc34 : Finset.Icc 3 4 = {3, 4} := by decide
  dsimp only [Ω, y, x] at hle
  simp only [hIcc34, Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, hLseq₁_zero 3 (by omega), hLseq₁_zero 4 (by omega),
    lowerCurvatureModulus_f2, hobj2, hobj4, zero_mul, sub_zero, add_zero,
    mul_zero, one_mul, Nat.reduceSubDiff] at hle
  rw [hmom1, hmom3] at hle
  have h2pos := TauCeti.nesterovWeight_pos 2
  have h3pos := TauCeti.nesterovWeight_pos 3
  have hlhs_nonneg : 0 ≤ TauCeti.nesterovWeight 2 ^ 2 * ‖emb (y₁ 3) - emb (x₁ 3)‖ ^ 2 +
      TauCeti.nesterovWeight 3 ^ 2 * ‖emb (y₁ 4) - emb (x₁ 4)‖ ^ 2 := by positivity
  have hz3' := mul_le_mul_of_nonneg_left (hz3.trans_eq hx3_norm) h2pos.le
  have hz4' := mul_le_mul_of_nonneg_left (hz4.trans_eq hx4_norm) h3pos.le
  have harith := eq34_rhs_arith hx3_lo hx3_hi hy3_lo hx4_lo hx4_hi hy4_lo hy4_hi
  linarith

private lemma eq34_repaired_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {h : H → EReal} {Ω : Set H} {C : ℝ} {y₀ yStarStar : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω 1 y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω 1 C) (hy₀ : h y₀ ≠ ⊤) (hySS : h yStarStar ≠ ⊤) :
    (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
        Lseq k * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
      1 * ∑ k ∈ Finset.Icc 3 4,
        TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤
      TauCeti.nesterovWeight 1 ^ 2 *
          (TauCeti.compositeObj f h (y 2) - TauCeti.compositeObj f h yStarStar) -
        TauCeti.nesterovWeight 3 ^ 2 *
          (TauCeti.compositeObj f h (y 4) - TauCeti.compositeObj f h yStarStar) +
        2 * 1 * (‖TauCeti.nesterovWeight 1 • (y 2 - y 1) + y 1 - yStarStar‖ ^ 2 -
            ‖TauCeti.nesterovWeight 3 • (y 4 - y 3) + y 3 - yStarStar‖ ^ 2) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
          (lowerCurvatureModulus f Ω - Lseq k) * TauCeti.nesterovWeight (k - 1) *
            ‖yStarStar - x k‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
          Lseq k * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStarStar‖ ^ 2 := by
  have hk3 := key_inequality hs hp hy₀ (by omega : 2 ≤ 3) hySS
  have hk4 := key_inequality hs hp hy₀ (by omega : 2 ≤ 4) hySS
  have hIcc34 : Finset.Icc 3 4 = {3, 4} := by decide
  rw [hIcc34, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  linarith

/-- Concrete 2-dimensional counterexample on `EuclideanSpace ℝ (Fin 2)` refuting printed
Equation (34) (`NonconvexFISTA_Ver6.tex:866–871`) at `n = 2` (`Icc 3 4`) with squared momentum
weights `a₁ ^ 2` and `a₃ ^ 2` (both with `‖yStarStar - y k‖ ^ 2` and with `‖yStarStar - x k‖ ^ 2`),
while confirming that the repaired inequality with linear weights `a₁` and `a₃` and
`‖yStarStar - x k‖ ^ 2` holds. -/
theorem eq34_printed_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Set E := Metric.closedBall 0 2
    let f : E → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2 - (1 / 2 : ℝ) * (y 1) ^ 2
    let h : E → EReal := Optimization.erealIndicator Ω
    let y₀ : E := EuclideanSpace.single 0 1
    let yStarStar : E := 0
    IsSmoothCompositeProblem f h Ω 1 2 ∧
      lowerCurvatureModulus f Ω = 1 ∧
      h y₀ ≠ ⊤ ∧
      h yStarStar ≠ ⊤ ∧
      ∃ y x v Lseq, IsMFISTASeq f h Ω 1 y₀ y x v Lseq ∧
        Tendsto y atTop (𝓝 yStarStar) ∧
        ¬ ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
              Lseq k * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
            1 * ∑ k ∈ Finset.Icc 3 4,
              TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤
            TauCeti.nesterovWeight 1 ^ 2 *
                (TauCeti.compositeObj f h (y 2) - TauCeti.compositeObj f h yStarStar) -
              TauCeti.nesterovWeight 3 ^ 2 *
                (TauCeti.compositeObj f h (y 4) - TauCeti.compositeObj f h yStarStar) +
              2 * 1 * (‖TauCeti.nesterovWeight 1 ^ 2 • (y 2 - y 1) + y 1 - yStarStar‖ ^ 2 -
                  ‖TauCeti.nesterovWeight 3 ^ 2 • (y 4 - y 3) + y 3 - yStarStar‖ ^ 2) +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
                (lowerCurvatureModulus f Ω - Lseq k) * TauCeti.nesterovWeight (k - 1) *
                  ‖yStarStar - y k‖ ^ 2 +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
                Lseq k * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStarStar‖ ^ 2) ∧
        ¬ ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
              Lseq k * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
            1 * ∑ k ∈ Finset.Icc 3 4,
              TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤
            TauCeti.nesterovWeight 1 ^ 2 *
                (TauCeti.compositeObj f h (y 2) - TauCeti.compositeObj f h yStarStar) -
              TauCeti.nesterovWeight 3 ^ 2 *
                (TauCeti.compositeObj f h (y 4) - TauCeti.compositeObj f h yStarStar) +
              2 * 1 * (‖TauCeti.nesterovWeight 1 ^ 2 • (y 2 - y 1) + y 1 - yStarStar‖ ^ 2 -
                  ‖TauCeti.nesterovWeight 3 ^ 2 • (y 4 - y 3) + y 3 - yStarStar‖ ^ 2) +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
                (lowerCurvatureModulus f Ω - Lseq k) * TauCeti.nesterovWeight (k - 1) *
                  ‖yStarStar - x k‖ ^ 2 +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
                Lseq k * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStarStar‖ ^ 2) ∧
        ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
              Lseq k * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
            1 * ∑ k ∈ Finset.Icc 3 4,
              TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤
            TauCeti.nesterovWeight 1 ^ 2 *
                (TauCeti.compositeObj f h (y 2) - TauCeti.compositeObj f h yStarStar) -
              TauCeti.nesterovWeight 3 ^ 2 *
                (TauCeti.compositeObj f h (y 4) - TauCeti.compositeObj f h yStarStar) +
              2 * 1 * (‖TauCeti.nesterovWeight 1 • (y 2 - y 1) + y 1 - yStarStar‖ ^ 2 -
                  ‖TauCeti.nesterovWeight 3 • (y 4 - y 3) + y 3 - yStarStar‖ ^ 2) +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
                (lowerCurvatureModulus f Ω - Lseq k) * TauCeti.nesterovWeight (k - 1) *
                  ‖yStarStar - x k‖ ^ 2 +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 4,
                Lseq k * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStarStar‖ ^ 2) := by
  intro E Ω f h y₀ yStarStar
  have hp := isSmoothCompositeProblem_indicator (fun u _ ↦ differentiable_f2 u) norm_gradient_f2_sub
  have hm : lowerCurvatureModulus f Ω = 1 := lowerCurvatureModulus_f2
  have hy₀_mem : y₀ ∈ Ω := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y₀‖ ^ 2 = 1 := by rw [norm_sq_e2]; simp [y₀]
    nlinarith [norm_nonneg y₀]
  have hySS_mem : yStarStar ∈ Ω := Metric.mem_closedBall_self (by norm_num)
  have hy₀_dom : h y₀ ≠ ⊤ := by simp [h, hy₀_mem]
  have hySS_dom : h yStarStar ≠ ⊤ := by simp [h, hySS_mem]
  have hy₀₁_dom : Optimization.erealIndicator (Metric.closedBall (0 : E1) 2) (ce1 1) ≠ ⊤ := by
    simp [Metric.mem_closedBall, dist_zero_right, norm_ce1]
  obtain ⟨y₁, x₁, v₁, Lseq₁, hs₁, -, -⟩ := exists_isMFISTASeq hp_g1 hy₀₁_dom
  let y : ℕ → E := fun k ↦ emb (y₁ k)
  let x : ℕ → E := fun k ↦ emb (x₁ k)
  let v : ℕ → E := fun k ↦ emb (v₁ k)
  have hs : IsMFISTASeq f h Ω 1 y₀ y x v Lseq₁ := isMFISTASeq_emb hs₁
  have hy_lim : Tendsto y atTop (𝓝 yStarStar) := by
    have hc : Tendsto (fun k ↦ emb (y₁ k)) atTop (𝓝 (emb 0)) :=
      continuous_emb.continuousAt.tendsto.comp (g1_tendsto_zero hs₁)
    rwa [show emb 0 = 0 from by ext i; fin_cases i <;> simp [emb]] at hc
  obtain ⟨x3s, y3s, x4s, y4s, _, _, _, hx3_eq, hy3_eq, hx4_eq, hy4_eq,
    hx3_lo, hx3_hi, hy3_lo, hy3_hi, hx4_lo, hx4_hi, hy4_lo, hy4_hi⟩ := g1_traj_coords hs₁
  have hy3_le : ‖0 - y 3‖ ^ 2 ≤ ‖0 - emb (x₁ 3)‖ ^ 2 := by
    dsimp [y]; rw [zero_sub, zero_sub, norm_neg, norm_neg, hy3_eq, hx3_eq, norm_emb, norm_emb,
      norm_ce1_sq, norm_ce1_sq]; nlinarith
  have hy4_le : ‖0 - y 4‖ ^ 2 ≤ ‖0 - emb (x₁ 4)‖ ^ 2 := by
    dsimp [y]; rw [zero_sub, zero_sub, norm_neg, norm_neg, hy4_eq, hx4_eq, norm_emb, norm_emb,
      norm_ce1_sq, norm_ce1_sq]; nlinarith
  exact ⟨hp, hm, hy₀_dom, hySS_dom, y, x, v, Lseq₁, hs, hy_lim,
    eq34_printed_refutation hs₁ y hy3_le hy4_le,
    eq34_printed_refutation hs₁ x le_rfl le_rfl,
    eq34_repaired_sum hs hp hy₀_dom hySS_dom⟩

end Eq34Counterexample

end Papers.arxiv_2508_13302

end
