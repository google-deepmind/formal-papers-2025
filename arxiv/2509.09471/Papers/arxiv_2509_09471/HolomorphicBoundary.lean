module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The Schwarz lemma for
   holomorphic and minimal disks at the boundary", arXiv:2509.09471,
   https://arxiv.org/abs/2509.09471. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09471.BallAutomorphism

import PaperLib.Analysis.SeveralComplexVariables.InvariantHarmonic.MobiusMeasure
import Papers.arxiv_2509_09471.ScalarEquality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Boundary Schwarz Lemmas for Holomorphic Disks

Formalization of Sections 1 and 2 of David Kalaj, *Boundary Schwarz lemmas for holomorphic and
conformal minimal disks* (`arXiv:2509.09471v4`):

- **Theorem `th:centered-holomorphic`** (`centered_holomorphic_interior_bound`,
  `centered_holomorphic_boundary_bound`): interior and boundary Schwarz bounds for centered
  holomorphic disks `F : 𝔻 → 𝔹_m` with `F 0 = 0`.
- **Corollary `cor:centered-affine`** (`centered_holomorphic_boundary_ge_one`,
  `centered_holomorphic_eq_linear_of_norm_eq_one`): centered boundary rigidity `‖F'(ζ)‖ ≥ 1`,
  with equality forcing `F(z) = conj ζ * z • u`.
- **Theorem `th:holomorphic-main`** (`holomorphic_boundary_schwarz`, `holomorphicExtremal`,
  `holomorphic_boundary_schwarz_sharp`, `holomorphic_boundary_schwarz_eq_iff`): noncentered
  boundary Schwarz estimate `‖F'(ζ)‖ ≥ 2 (1 - ‖F(0)‖)² / (1 - ‖F(0)‖² + ‖F'(0)‖)`, sharpness,
  and complete classification of equality extremals as one-dimensional Blaschke-type disks.
- **Remark `rem:explicit-noncentered`** (`norm_deriv_zero_le_sqrt_one_sub`,
  `norm_deriv_zero_le_one_sub_sq_dim_one`, `holomorphic_boundary_explicit_bound`,
  `holomorphic_boundary_explicit_bound_dim_one`, `holomorphic_boundary_explicit_bound_scalar`):
  derivative bounds at the origin and explicit center-only lower bounds.
- **Intended-domain witness** (`witness_holomorphic_main_dim_two`): explicit non-degenerate
  extremal disk in `ℂ²` attaining `‖F'(1)‖ = 4 / 9`.
-/

public section

namespace Papers.arxiv_2509_09471

open Filter Metric Set Topology
open scoped InnerProductSpace

/-! ### Private Helpers -/

private lemma one_le_of_norm_eq_one {m : ℕ} {u : EuclideanSpace ℂ (Fin m)} (hu : ‖u‖ = 1) :
    1 ≤ m :=
  Nat.pos_of_ne_zero fun hm ↦ by subst hm; simp [Subsingleton.elim u 0] at hu

private lemma strictConvexSpace_euclideanComplex (m : ℕ) :
    StrictConvexSpace ℝ (EuclideanSpace ℂ (Fin m)) :=
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin m)) :=
    InnerProductSpace.rclikeToReal ℂ (EuclideanSpace ℂ (Fin m))
  InnerProductSpace.toUniformConvexSpace.toStrictConvexSpace

private lemma hasAngularDerivAtVec_congr_on_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F G : ℂ → E} {ζ : ℂ} {u d : E} (hFG : EqOn F G (ball 0 1))
    (hG : HasAngularDerivAtVec G ζ u d) : HasAngularDerivAtVec F ζ u d := by
  obtain ⟨hζ, hu, hlim⟩ := hasAngularDerivAtVec_iff.mp hG
  rw [hasAngularDerivAtVec_iff]
  refine ⟨hζ, hu, hasNontangentialLimitVec_iff.mpr fun M hM ↦
    (hasNontangentialLimitVec_iff.mp hlim M hM).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [hFG (Complex.stolzRegion_subset_ball ζ M hz)]

private lemma hasAngularDerivAtVec_unique_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℂ → E} {ζ : ℂ} {u₁ u₂ d₁ d₂ : E}
    (h₁ : HasAngularDerivAtVec F ζ u₁ d₁) (h₂ : HasAngularDerivAtVec F ζ u₂ d₂) :
    d₁ = d₂ := by
  obtain ⟨hζ, _, hlim₁⟩ := hasAngularDerivAtVec_iff.mp h₁
  obtain ⟨_, _, hlim₂⟩ := hasAngularDerivAtVec_iff.mp h₂
  obtain rfl : u₁ = u₂ := h₁.hasNontangentialLimitVec.unique hζ h₂.hasNontangentialLimitVec
  exact hlim₁.unique hζ hlim₂

private noncomputable def toFinOne : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 0 (1 : ℂ))

private lemma norm_toFinOne (z : ℂ) : ‖toFinOne z‖ = ‖z‖ := by simp [toFinOne, norm_smul]

private lemma norm_deriv_comp_toFinOne {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ‖deriv (toFinOne ∘ f) 0‖ = ‖deriv f 0‖ := by
  have hf0 := (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  rw [(toFinOne.hasFDerivAt.comp_hasDerivAt 0 hf0).deriv, norm_toFinOne]

/-! ### Section 1: Centered Holomorphic Estimate (`th:centered-holomorphic`) -/

/-- **Theorem `th:centered-holomorphic` (interior estimate, `eq:interior-centered`,
`main.tex:196-200`)**: for a holomorphic disk `F : 𝔻 → 𝔹_m` with `F 0 = 0`,
`‖F z‖ ≤ ‖z‖ * ((‖z‖ + ‖F'(0)‖) / (1 + ‖z‖ * ‖F'(0)‖)) ≤ ‖z‖` for all `z ∈ 𝔻`. -/
theorem centered_holomorphic_interior_bound {m : ℕ} {F : ℂ → EuclideanSpace ℂ (Fin m)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1))
    (hF0 : F 0 = 0) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖F z‖ ≤ ‖z‖ * ((‖z‖ + ‖deriv F 0‖) / (1 + ‖z‖ * ‖deriv F 0‖)) ∧
        ‖z‖ * ((‖z‖ + ‖deriv F 0‖) / (1 + ‖z‖ * ‖deriv F 0‖)) ≤ ‖z‖ := by
  set A : ℝ := ‖deriv F 0‖
  have hmaps_cl : MapsTo F (ball 0 1) (closedBall (F 0) 1) :=
    hF0.symm ▸ fun _ hz ↦ ball_subset_closedBall (hmaps hz)
  have hA_le : A ≤ 1 := Complex.norm_deriv_le_one_of_mapsTo_ball hF hmaps_cl one_pos
  have hA_nn : 0 ≤ A := norm_nonneg _
  intro z hz
  have hρ_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hρ_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hden_pos : 0 < 1 + ‖z‖ * A := by positivity
  refine ⟨?_, (mul_le_mul_of_nonneg_left
    ((div_le_one hden_pos).mpr (by nlinarith)) hρ_nn).trans_eq (mul_one _)⟩
  rcases hA_le.eq_or_lt with hA1 | hA_lt
  · have _ := strictConvexSpace_euclideanComplex m
    have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hF hmaps_cl
      (mem_ball_self one_pos) (by simpa [dslope_same, A] using hA1)
    have hFz : F z = z • deriv F 0 := by simpa [hF0, dslope_same] using haff hz
    rw [hFz, norm_smul, show ‖deriv F 0‖ = 1 from hA1, hA1, mul_one,
      add_comm ‖z‖ 1, div_self (by positivity : (0 : ℝ) < 1 + ‖z‖).ne', mul_one]
  · let f : ℂ → EuclideanSpace ℂ (Fin m) := dslope F 0
    have hf_diff : DifferentiableOn ℂ f (ball 0 1) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hF
    have hf0 : f 0 = deriv F 0 := dslope_same F 0
    have hFz_eq : ∀ w : ℂ, F w = w • f w := fun w ↦ by
      simpa [f, hF0] using (sub_smul_dslope F 0 w).symm
    have hf_le : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ 1 := fun w hw ↦ by
      simpa [f] using Complex.norm_dslope_le_div_of_mapsTo_ball hF hmaps_cl hw
    have hf_maps : MapsTo f (ball 0 1) (ball 0 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      refine (hf_le w hw).lt_of_ne fun hfw ↦ hA_lt.ne ?_
      have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hf_diff hw
        (fun x hx ↦ by simpa [hfw] using hf_le x hx) (mem_ball_self one_pos)
      simpa [hf0, hfw] using hconst
    set a : EuclideanSpace ℂ (Fin m) := f 0
    have ha_norm : ‖a‖ = A := congrArg norm hf0
    have ha_lt : ‖a‖ < 1 := ha_norm.symm ▸ hA_lt
    have ha_ball : a ∈ ball (0 : EuclideanSpace ℂ (Fin m)) 1 := mem_ball_zero_iff.mpr ha_lt
    have hg_bound : ‖Complex.unitBallMobius a (f z)‖ ≤ ‖z‖ :=
      Complex.norm_le_norm_of_mapsTo_ball
        ((Complex.differentiableOn_unitBallMobius ha_ball).comp hf_diff hf_maps)
        (fun w hw ↦ ball_subset_closedBall (Complex.mapsTo_unitBallMobius ha_ball (hf_maps hw)))
        (Complex.unitBallMobius_self a) hρ_lt
    set x : ℝ := ‖f z‖; set ρ : ℝ := ‖z‖
    have hx_lt : x < 1 := mem_ball_zero_iff.mp (hf_maps hz); have hx_nn : 0 ≤ x := norm_nonneg _
    have hid := Complex.one_sub_norm_unitBallMobius_sq ha_ball (hf_maps hz); rw [ha_norm] at hid
    have hinner_ge : 1 - A * x ≤ ‖(1 : ℂ) - ⟪a, f z⟫_ℂ‖ := by
      have hcs : ‖⟪a, f z⟫_ℂ‖ ≤ A * x := by simpa [ha_norm] using norm_inner_le_norm a (f z)
      have htri := norm_sub_norm_le (1 : ℂ) ⟪a, f z⟫_ℂ; rw [norm_one] at htri; linarith
    have hden_sq_pos : 0 < ‖(1 : ℂ) - ⟪a, f z⟫_ℂ‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr
        (PaperLib.Complex.one_sub_inner_ne_zero_of_mem_ball_closedBall ha_ball
          (mem_closedBall_zero_iff.mpr hx_lt.le)))
    have h1ρ2_le : 1 - ρ ^ 2 ≤ 1 - ‖Complex.unitBallMobius a (f z)‖ ^ 2 := by
      nlinarith [norm_nonneg (Complex.unitBallMobius a (f z))]
    rw [hid, le_div_iff₀ hden_sq_pos] at h1ρ2_le
    have hquad_ineq : (1 - ρ ^ 2) * (1 - A * x) ^ 2 ≤ (1 - A ^ 2) * (1 - x ^ 2) := by
      have h1Ax : 0 ≤ 1 - A * x := by nlinarith
      exact (mul_le_mul_of_nonneg_left
        (by nlinarith [norm_nonneg ((1 : ℂ) - ⟪a, f z⟫_ℂ)]) (by nlinarith)).trans h1ρ2_le
    have hfact : ((1 - A * ρ) * x - (A - ρ)) * ((1 + A * ρ) * x - (A + ρ)) ≤ 0 := by nlinarith
    have hx_le : x ≤ (ρ + A) / (1 + ρ * A) := by
      rw [le_div_iff₀ hden_pos]
      by_contra hgt; push Not at hgt
      have hf2 : 0 < (1 + A * ρ) * x - (A + ρ) := by
        linarith [mul_comm ρ A, mul_comm x (1 + A * ρ)]
      have h1Ar_pos : 0 < 1 - A * ρ := by nlinarith
      have hmul_pos : 0 < (1 + A * ρ) * ((1 - A * ρ) * x - (A - ρ)) := by
        have h1 := mul_lt_mul_of_pos_left (by linarith : A + ρ < (1 + A * ρ) * x) h1Ar_pos
        have h2 : 0 ≤ 2 * ρ * (1 - A ^ 2) := mul_nonneg (by positivity) (by nlinarith)
        have hring : (1 + A * ρ) * ((1 - A * ρ) * x - (A - ρ)) =
            (1 - A * ρ) * ((1 + A * ρ) * x) - (1 - A * ρ) * (A + ρ) + 2 * ρ * (1 - A ^ 2) := by
          ring
        linarith
      exact (mul_pos (pos_of_mul_pos_right hmul_pos (by linarith)) hf2).not_ge hfact
    rw [hFz_eq z, norm_smul]
    exact mul_le_mul_of_nonneg_left hx_le hρ_nn

/-- **Theorem `th:centered-holomorphic` (boundary estimate, `eq:boundary-centered`,
`main.tex:202-207`)**: if `F : 𝔻 → 𝔹_m` is holomorphic with `F 0 = 0` and has angular derivative
`d` at `ζ ∈ ∂𝔻` with boundary value `u ∈ ∂𝔹_m`, then `2 / (1 + ‖F'(0)‖) ≤ ‖d‖`. -/
theorem centered_holomorphic_boundary_bound {m : ℕ} {F : ℂ → EuclideanSpace ℂ (Fin m)}
    {ζ : ℂ} {u d : EuclideanSpace ℂ (Fin m)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1))
    (hF0 : F 0 = 0) (hderiv : HasAngularDerivAtVec F ζ u d) :
    2 / (1 + ‖deriv F 0‖) ≤ ‖d‖ := by
  obtain ⟨hζ, hu, _⟩ := hasAngularDerivAtVec_iff.mp hderiv
  set A : ℝ := ‖deriv F 0‖
  have hA_nn : 0 ≤ A := norm_nonneg _
  have hlim_lhs : Tendsto (fun r : ℝ ↦ (1 + r) / (1 + A * r)) (𝓝[<] 1) (𝓝 (2 / (1 + A))) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (1 + r) / (1 + A * r)) 1 :=
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simp; linarith)
    exact (show (1 + (1 : ℝ)) / (1 + A * 1) = 2 / (1 + A) by ring) ▸
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim_lhs hderiv.tendsto_radial_norm_div ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hrz_norm : ‖(r : ℂ) * ζ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hζ, mul_one]
  have hint := (centered_holomorphic_interior_bound hF hmaps hF0 _
    (by rwa [mem_ball_zero_iff, hrz_norm])).1
  rw [hrz_norm] at hint
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1Ar : 0 < 1 + A * r := by positivity
  have htri : 1 - ‖F ((r : ℂ) * ζ)‖ ≤ ‖u - F ((r : ℂ) * ζ)‖ := by
    simpa [hu] using norm_sub_norm_le u (F ((r : ℂ) * ζ))
  have halg : (1 + r) / (1 + A * r) = (1 - r * ((r + A) / (1 + r * A))) / (1 - r) := by
    have h1rA : 1 + r * A ≠ 0 := by linarith
    field_simp [h1r.ne', h1Ar.ne', h1rA]; ring
  rw [halg]
  exact div_le_div_of_nonneg_right (by linarith) h1r.le

/-! ### Section 2: Centered Rigidity (`cor:centered-affine`) -/

/-- **Corollary `cor:centered-affine` (lower bound `1`, `main.tex:276-281`)**: in the centered
case `F 0 = 0`, any finite angular derivative at a boundary contact point satisfies `1 ≤ ‖d‖`. -/
theorem centered_holomorphic_boundary_ge_one {m : ℕ} {F : ℂ → EuclideanSpace ℂ (Fin m)}
    {ζ : ℂ} {u d : EuclideanSpace ℂ (Fin m)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1))
    (hF0 : F 0 = 0) (hderiv : HasAngularDerivAtVec F ζ u d) :
    1 ≤ ‖d‖ := by
  have hA : ‖deriv F 0‖ ≤ 1 := Complex.norm_deriv_le_one_of_mapsTo_ball hF
    (hF0.symm ▸ fun _ hz ↦ ball_subset_closedBall (hmaps hz)) one_pos
  have hge : 1 ≤ 2 / (1 + ‖deriv F 0‖) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖deriv F 0‖)).mpr (by linarith)
  exact hge.trans (centered_holomorphic_boundary_bound hF hmaps hF0 hderiv)

/-- **Corollary `cor:centered-affine` (rigidity, `main.tex:276-286`)**: if `F : 𝔻 → 𝔹_m` is
holomorphic with `F 0 = 0`, angular derivative `d` at `ζ ∈ ∂𝔻` with boundary value `u ∈ ∂𝔹_m`,
and `‖d‖ = 1`, then `F z = (starRingEnd ℂ ζ * z) • u` for all `z ∈ 𝔻`. -/
theorem centered_holomorphic_eq_linear_of_norm_eq_one {m : ℕ}
    {F : ℂ → EuclideanSpace ℂ (Fin m)} {ζ : ℂ} {u d : EuclideanSpace ℂ (Fin m)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1))
    (hF0 : F 0 = 0) (hderiv : HasAngularDerivAtVec F ζ u d) (hd : ‖d‖ = 1) :
    ∀ z ∈ ball (0 : ℂ) 1, F z = (starRingEnd ℂ ζ * z) • u := by
  obtain ⟨hζ, _, _⟩ := hasAngularDerivAtVec_iff.mp hderiv
  have hmaps_cl : MapsTo F (ball 0 1) (closedBall (F 0) 1) :=
    hF0.symm ▸ fun _ hz ↦ ball_subset_closedBall (hmaps hz)
  have hA_le : ‖deriv F 0‖ ≤ 1 := Complex.norm_deriv_le_one_of_mapsTo_ball hF hmaps_cl one_pos
  have hbd := centered_holomorphic_boundary_bound hF hmaps hF0 hderiv
  rw [hd, div_le_iff₀ (by positivity : (0 : ℝ) < 1 + ‖deriv F 0‖)] at hbd
  have hA_eq : ‖deriv F 0‖ = 1 := le_antisymm hA_le (by linarith)
  have _ := strictConvexSpace_euclideanComplex m
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hF hmaps_cl
    (mem_ball_self one_pos) (by simpa [dslope_same] using hA_eq)
  have hFz : ∀ z ∈ ball (0 : ℂ) 1, F z = z • deriv F 0 := fun z hz ↦ by
    simpa [hF0, dslope_same] using haff hz
  have hlim₂ : Tendsto (fun r : ℝ ↦ F ((r : ℂ) * ζ)) (𝓝[<] 1) (𝓝 (ζ • deriv F 0)) := by
    have ht : Tendsto (fun r : ℝ ↦ ((r : ℂ) * ζ) • deriv F 0) (𝓝[<] 1) (𝓝 (ζ • deriv F 0)) := by
      simpa using (((Complex.continuous_ofReal.tendsto 1).mono_left
        nhdsWithin_le_nhds).mul_const ζ).smul_const (deriv F 0)
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    refine (hFz _ ?_).symm
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hζ, mul_one]
    exact hr1
  have hu_eq : u = ζ • deriv F 0 :=
    tendsto_nhds_unique (hderiv.hasNontangentialLimitVec.tendsto_radial hζ) hlim₂
  have hder_eq : deriv F 0 = starRingEnd ℂ ζ • u := by
    rw [hu_eq, smul_smul, Complex.conj_mul', hζ, Complex.ofReal_one, one_pow, one_smul]
  intro z hz
  rw [hFz z hz, hder_eq, smul_smul, mul_comm]

/-! ### Section 3: Noncentered Boundary Schwarz Lemma and Extremals (`th:holomorphic-main`) -/

private lemma unitBallMobius_comp_boundary_chain {m : ℕ} {F : ℂ → EuclideanSpace ℂ (Fin m)}
    {ζ : ℂ} {u d : EuclideanSpace ℂ (Fin m)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1))
    (hderiv : HasAngularDerivAtVec F ζ u d) :
    let a := F 0
    let G := Complex.unitBallMobius a ∘ F
    let dG := fderiv ℂ (Complex.unitBallMobius a) u d
    DifferentiableOn ℂ G (ball 0 1) ∧ MapsTo G (ball 0 1) (ball 0 1) ∧ G 0 = 0 ∧
      HasAngularDerivAtVec G ζ (Complex.unitBallMobius a u) dG ∧
      2 * (1 - ‖a‖ ^ 2) / (1 - ‖a‖ ^ 2 + ‖deriv F 0‖) ≤ 2 / (1 + ‖deriv G 0‖) ∧
      2 / (1 + ‖deriv G 0‖) ≤ ‖dG‖ ∧ ‖dG‖ ≤ (1 + ‖a‖) / (1 - ‖a‖) * ‖d‖ := by
  intro a G dG
  obtain ⟨_, hu, _⟩ := hasAngularDerivAtVec_iff.mp hderiv
  have hm : 1 ≤ m := one_le_of_norm_eq_one hu
  have ha_ball : a ∈ ball (0 : EuclideanSpace ℂ (Fin m)) 1 := hmaps (mem_ball_self one_pos)
  have hr1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha_ball
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) :=
    (Complex.differentiableOn_unitBallMobius ha_ball).comp hF hmaps
  have hG_maps : MapsTo G (ball 0 1) (ball 0 1) :=
    (Complex.mapsTo_unitBallMobius ha_ball).comp hmaps
  have hG0 : G 0 = 0 := Complex.unitBallMobius_self a
  have hφ_u :
      HasFDerivAt (Complex.unitBallMobius a) (fderiv ℂ (Complex.unitBallMobius a) u) u :=
    (hasFDerivAt_unitBallMobius
      (PaperLib.Complex.one_sub_inner_ne_zero_of_mem_ball_closedBall ha_ball
        (mem_closedBall_zero_iff.mpr hu.le))).differentiableAt.hasFDerivAt
  have hG_deriv : HasAngularDerivAtVec G ζ (Complex.unitBallMobius a u) dG :=
    hderiv.comp_hasFDerivAt hφ_u (mem_sphere_zero_iff_norm.mp
      (PaperLib.Complex.mapsTo_sphere_unitBallMobius ha_ball (mem_sphere_zero_iff_norm.mpr hu)))
  have hφ_a :
      HasFDerivAt (Complex.unitBallMobius a) (fderiv ℂ (Complex.unitBallMobius a) a) a :=
    (hasFDerivAt_unitBallMobius
      (PaperLib.Complex.one_sub_inner_ne_zero_of_mem_ball_closedBall ha_ball
        (ball_subset_closedBall ha_ball))).differentiableAt.hasFDerivAt
  have hF0_deriv := (hF.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have h1r2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hG0_norm : ‖deriv G 0‖ ≤ ‖deriv F 0‖ / (1 - ‖a‖ ^ 2) := by
    rw [(hφ_a.comp_hasDerivAt 0 hF0_deriv).deriv, div_eq_inv_mul,
      ← norm_fderiv_unitBallMobius_self hm hr1]
    exact (fderiv ℂ (Complex.unitBallMobius a) a).le_opNorm (deriv F 0)
  have hstep1 : 2 * (1 - ‖a‖ ^ 2) / (1 - ‖a‖ ^ 2 + ‖deriv F 0‖) ≤ 2 / (1 + ‖deriv G 0‖) := by
    have hEq : 2 * (1 - ‖a‖ ^ 2) / (1 - ‖a‖ ^ 2 + ‖deriv F 0‖) =
        2 / (1 + ‖deriv F 0‖ / (1 - ‖a‖ ^ 2)) := by
      have hden : 1 - ‖a‖ ^ 2 + ‖deriv F 0‖ ≠ 0 := by positivity
      field_simp [h1r2.ne', hden]
    rw [hEq]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
  refine ⟨hG_diff, hG_maps, hG0, hG_deriv, hstep1,
    centered_holomorphic_boundary_bound hG_diff hG_maps hG0 hG_deriv,
    ((fderiv ℂ (Complex.unitBallMobius a) u).le_opNorm d).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_unitBallMobius_le hr1 (mem_closedBall_zero_iff.mpr hu.le)) (norm_nonneg d))⟩

/-- **Theorem `th:holomorphic-main` (noncentered boundary estimate, `eq:main-holomorphic-bound`,
`main.tex:73-77`)**: for a holomorphic disk `F : 𝔻 → 𝔹_m` with angular derivative `d` at
`ζ ∈ ∂𝔻` and boundary value `u ∈ ∂𝔹_m`,
`2 * (1 - ‖F 0‖)² / (1 - ‖F 0‖² + ‖F'(0)‖) ≤ ‖d‖`. -/
theorem holomorphic_boundary_schwarz {m : ℕ} {F : ℂ → EuclideanSpace ℂ (Fin m)}
    {ζ : ℂ} {u d : EuclideanSpace ℂ (Fin m)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1))
    (hderiv : HasAngularDerivAtVec F ζ u d) :
    2 * (1 - ‖F 0‖) ^ 2 / (1 - ‖F 0‖ ^ 2 + ‖deriv F 0‖) ≤ ‖d‖ := by
  set r : ℝ := ‖F 0‖
  have hr1 : r < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have hr0 : 0 ≤ r := norm_nonneg _
  obtain ⟨_, _, _, _, h1, h2, h3⟩ := unitBallMobius_comp_boundary_chain hF hmaps hderiv
  have h1pr : 0 < 1 + r := by linarith
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hmul := mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) (div_nonneg h1mr.le h1pr.le)
  have hlhs : (1 - r) / (1 + r) * (2 * (1 - r ^ 2) / (1 - r ^ 2 + ‖deriv F 0‖)) =
      2 * (1 - r) ^ 2 / (1 - r ^ 2 + ‖deriv F 0‖) := by
    have hden : 1 - r ^ 2 + ‖deriv F 0‖ ≠ 0 := by nlinarith [norm_nonneg (deriv F 0)]
    field_simp [h1pr.ne', hden]; ring
  have hrhs : (1 - r) / (1 + r) * ((1 + r) / (1 - r) * ‖d‖) = ‖d‖ := by
    field_simp [h1pr.ne', h1mr.ne']
  rwa [hlhs, hrhs] at hmul

/-- One-dimensional Blaschke-type extremal family (`eq:holomorphic-extremals`, `main.tex:87-95`):
`F(z) = ((r + B_t(z)) / (1 + r * B_t(z))) • u`. -/
noncomputable def holomorphicExtremal {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) (r t : ℝ) (z : ℂ) :
    EuclideanSpace ℂ (Fin m) :=
  (((r : ℂ) + blaschkeExtremal t z) / (1 + (r : ℂ) * blaschkeExtremal t z)) • u

/-- Defining formula for `holomorphicExtremal`. -/
theorem holomorphicExtremal_def {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) (r t : ℝ) (z : ℂ) :
    holomorphicExtremal u r t z =
      (((r : ℂ) + blaschkeExtremal t z) / (1 + (r : ℂ) * blaschkeExtremal t z)) • u := by
  rfl

/-- Evaluation of `holomorphicExtremal` at `z = 0`. -/
@[simp]
theorem holomorphicExtremal_zero {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) (r t : ℝ) :
    holomorphicExtremal u r t 0 = (r : ℂ) • u := by
  simp [holomorphicExtremal, blaschkeExtremal_zero]

/-- Evaluation of `holomorphicExtremal` at `z = 1` for `r ≥ 0` and `t ≥ 0`. -/
theorem holomorphicExtremal_one {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) {r t : ℝ}
    (hr0 : 0 ≤ r) (ht0 : 0 ≤ t) : holomorphicExtremal u r t 1 = u := by
  rw [holomorphicExtremal_def, blaschkeExtremal_apply_one ht0, mul_one, add_comm (r : ℂ) 1]
  have h1r : (1 : ℂ) + (r : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < 1 + r).ne'
  rw [div_self h1r, one_smul]

/-- `holomorphicExtremal u r t` is holomorphic on `𝔻` for `r ∈ [0, 1)` and `t ∈ [0, 1]`. -/
theorem holomorphicExtremal_differentiableOn {m : ℕ} (u : EuclideanSpace ℂ (Fin m))
    {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    DifferentiableOn ℂ (holomorphicExtremal u r t) (ball (0 : ℂ) 1) := by
  have hB := differentiableOn_blaschkeExtremal ht0 ht1
  refine (((differentiableOn_const (r : ℂ)).add hB).div
    ((differentiableOn_const (1 : ℂ)).add ((differentiableOn_const (r : ℂ)).mul hB))
    fun z hz h0 ↦ ?_).smul_const u
  have hlt : ‖(r : ℂ) * blaschkeExtremal t z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    have hBz := mem_ball_zero_iff.mp (mapsTo_ball_blaschkeExtremal ht0 ht1 hz)
    nlinarith [norm_nonneg (blaschkeExtremal t z)]
  have h1 : (r : ℂ) * blaschkeExtremal t z = -1 := eq_neg_of_add_eq_zero_right h0
  rw [h1, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- `holomorphicExtremal u r t` maps `𝔻` into `𝔹_m` for `‖u‖ = 1`, `r ∈ [0, 1)`, `t ∈ [0, 1]`. -/
theorem holomorphicExtremal_mapsTo_ball {m : ℕ} {u : EuclideanSpace ℂ (Fin m)} (hu : ‖u‖ = 1)
    {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    MapsTo (holomorphicExtremal u r t) (ball (0 : ℂ) 1) (ball 0 1) := fun z hz ↦ by
  rw [show holomorphicExtremal u r t z =
      Complex.unitBallMobius ((r : ℂ) • u) ((-(blaschkeExtremal t z)) • u) by
    rw [unitBallMobius_smul_unit hu r (-(blaschkeExtremal t z)), sub_neg_eq_add, mul_neg,
      sub_neg_eq_add, holomorphicExtremal_def]]
  exact Complex.mapsTo_unitBallMobius
    (by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0, hu, mul_one])
    (by rw [mem_ball_zero_iff, norm_smul, norm_neg, hu, mul_one]
        exact mem_ball_zero_iff.mp (mapsTo_ball_blaschkeExtremal ht0 ht1 hz))

/-- Complex derivative of `holomorphicExtremal u r t` at `0` (`main.tex:98, 566`). -/
theorem holomorphicExtremal_hasDerivAt_zero {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) (r t : ℝ) :
    HasDerivAt (holomorphicExtremal u r t) ((((1 - r ^ 2) * t : ℝ) : ℂ) • u) 0 := by
  have hB := hasDerivAt_blaschkeExtremal_zero t
  have hnum : HasDerivAt (fun z ↦ (r : ℂ) + blaschkeExtremal t z) (t : ℂ) 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) (r : ℂ)).fun_add hB
  have hden : HasDerivAt (fun z ↦ (1 : ℂ) + (r : ℂ) * blaschkeExtremal t z)
      ((r : ℂ) * (t : ℂ)) 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add
      ((hasDerivAt_const (0 : ℂ) (r : ℂ)).fun_mul hB)
  have hquot : HasDerivAt
      (fun z ↦ ((r : ℂ) + blaschkeExtremal t z) / (1 + (r : ℂ) * blaschkeExtremal t z))
      (((1 - r ^ 2) * t : ℝ) : ℂ) 0 := by
    convert hnum.fun_div hden (by simp [blaschkeExtremal_zero]) using 1
    simp [blaschkeExtremal_zero]; ring
  exact hquot.smul_const u

/-- Angular derivative of `holomorphicExtremal u r t` at `1` (`main.tex:102-104, 570-571`). -/
theorem holomorphicExtremal_hasAngularDerivAt_one {m : ℕ} {u : EuclideanSpace ℂ (Fin m)}
    (hu : ‖u‖ = 1) {r t : ℝ} (hr0 : 0 ≤ r) (ht0 : 0 ≤ t) :
    HasAngularDerivAtVec (holomorphicExtremal u r t) 1 u
      ((((1 - r) / (1 + r) * (2 / (1 + t)) : ℝ) : ℂ) • u) := by
  have hB := hasDerivAt_blaschkeExtremal_one ht0
  have hB1 := blaschkeExtremal_apply_one ht0
  have h1r : (1 : ℂ) + (r : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < 1 + r).ne'
  have hnum : HasDerivAt (fun z ↦ (r : ℂ) + blaschkeExtremal t z)
      ((2 / (1 + t) : ℝ) : ℂ) 1 := by
    simpa using (hasDerivAt_const (1 : ℂ) (r : ℂ)).fun_add hB
  have hden : HasDerivAt (fun z ↦ (1 : ℂ) + (r : ℂ) * blaschkeExtremal t z)
      ((r : ℂ) * ((2 / (1 + t) : ℝ) : ℂ)) 1 := by
    simpa using (hasDerivAt_const (1 : ℂ) (1 : ℂ)).fun_add
      ((hasDerivAt_const (1 : ℂ) (r : ℂ)).fun_mul hB)
  have hquot : HasDerivAt
      (fun z ↦ ((r : ℂ) + blaschkeExtremal t z) / (1 + (r : ℂ) * blaschkeExtremal t z))
      (((1 - r) / (1 + r) * (2 / (1 + t)) : ℝ) : ℂ) 1 := by
    convert hnum.fun_div hden (by simpa [hB1] using h1r) using 1
    rw [hB1, mul_one]
    have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < 1 + t).ne'
    push_cast; field_simp [h1r, h1t]; ring
  have hder : HasDerivAt (holomorphicExtremal u r t)
      ((((1 - r) / (1 + r) * (2 / (1 + t)) : ℝ) : ℂ) • u) 1 := hquot.smul_const u
  have hF1 := holomorphicExtremal_one u hr0 ht0
  simpa [hF1] using hasAngularDerivAtVec_of_hasDerivAt hder norm_one (by rwa [hF1])

/-- **Theorem `th:holomorphic-main` (sharpness, `main.tex:78, 96-105, 556-579`)**: every
`holomorphicExtremal u r t` (`u ∈ ∂𝔹_m`, `0 ≤ r < 1`, `0 ≤ t ≤ 1`) satisfies all hypotheses of
`holomorphic_boundary_schwarz` and attains exact equality. -/
theorem holomorphic_boundary_schwarz_sharp {m : ℕ} {u : EuclideanSpace ℂ (Fin m)}
    (hu : u ∈ sphere (0 : EuclideanSpace ℂ (Fin m)) 1) {r t : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let F := holomorphicExtremal u r t
    let d : EuclideanSpace ℂ (Fin m) := ((((1 - r) / (1 + r)) * (2 / (1 + t)) : ℝ) : ℂ) • u
    DifferentiableOn ℂ F (ball 0 1) ∧ MapsTo F (ball 0 1) (ball 0 1) ∧ F 0 = (r : ℂ) • u ∧
      ‖deriv F 0‖ = (1 - r ^ 2) * t ∧ HasAngularDerivAtVec F 1 u d ∧
      ‖d‖ = 2 * (1 - ‖F 0‖) ^ 2 / (1 - ‖F 0‖ ^ 2 + ‖deriv F 0‖) := by
  intro F d
  have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hF0 : F 0 = (r : ℂ) • u := holomorphicExtremal_zero u r t
  have hF0_norm : ‖F 0‖ = r := by
    rw [hF0, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0, hu', mul_one]
  have hder0 : ‖deriv F 0‖ = (1 - r ^ 2) * t := by
    rw [(holomorphicExtremal_hasDerivAt_zero u r t).deriv, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by nlinarith) ht0), hu', mul_one]
  have hd_norm : ‖d‖ = (1 - r) / (1 + r) * (2 / (1 + t)) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu', mul_one]
  refine ⟨holomorphicExtremal_differentiableOn u hr0 hr1 ht0 ht1,
    holomorphicExtremal_mapsTo_ball hu' hr0 hr1 ht0 ht1, hF0, hder0,
    holomorphicExtremal_hasAngularDerivAt_one hu' hr0 ht0, ?_⟩
  rw [hd_norm, hF0_norm, hder0,
    show 1 - r ^ 2 + (1 - r ^ 2) * t = (1 - r) * (1 + r) * (1 + t) by ring]
  have h1r : (0 : ℝ) < 1 - r := sub_pos.mpr hr1
  have h1pr : (0 : ℝ) < 1 + r := by linarith
  have h1pt : (0 : ℝ) < 1 + t := by linarith
  field_simp [h1r.ne', h1pr.ne', h1pt.ne']

private lemma scalar_centered_boundary_bound {f : ℂ → ℂ} {d : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0) (hderiv : Complex.HasAngularDerivAt f 1 1 d) :
    2 / (1 + ‖deriv f 0‖) ≤ ‖d‖ := by
  have hbd := centered_holomorphic_boundary_bound
    (toFinOne.differentiable.comp_differentiableOn hf)
    (fun z hz ↦ by simpa [mem_ball_zero_iff, norm_toFinOne] using mem_ball_zero_iff.mp (hmaps hz))
    (by simp [hf0])
    ((hasAngularDerivAtVec_iff_complex.mpr hderiv).comp_hasFDerivAt
      toFinOne.hasFDerivAt (by simp [norm_toFinOne]))
  rwa [norm_deriv_comp_toFinOne hf, norm_toFinOne] at hbd

private lemma eq_zero_of_norm_sq_le_one_sub_blaschke {m : ℕ}
    {H : ℂ → EuclideanSpace ℂ (Fin m)} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hH_diff : DifferentiableOn ℂ H (ball 0 1))
    (hH_bd : ∀ w ∈ ball (0 : ℂ) 1, ‖H w‖ ^ 2 ≤ 1 - ‖blaschkeExtremal t w‖ ^ 2) :
    ∀ z ∈ ball (0 : ℂ) 1, H z = 0 := by
  set φ : ℂ → ℝ := fun w ↦ 1 - ‖blaschkeExtremal t w‖ ^ 2
  have hφ_uc : UniformContinuousOn φ (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      (continuousOn_const.sub ((continuousOn_closedBall_blaschkeExtremal ht0 ht1).norm.pow 2))
  intro z hz
  by_contra hHz
  set ε : ℝ := ‖H z‖ ^ 2 / 2
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hφ_uc ε hε
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set ρ : ℝ := max ((‖z‖ + 1) / 2) (1 - min (δ / 2) (1 / 2))
  have hz_lt_ρ : ‖z‖ < ρ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hρ_pos : 0 < ρ := (norm_nonneg z).trans_lt hz_lt_ρ
  have hρ_lt1 : ρ < 1 := max_lt (by linarith) (by linarith [lt_min (half_pos hδ) one_half_pos])
  have h1mρ_lt : 1 - ρ < δ := by
    linarith [le_max_right ((‖z‖ + 1) / 2) (1 - min (δ / 2) (1 / 2)), min_le_left (δ / 2) (1 / 2)]
  have hH_dcl : DiffContOnCl ℂ H (ball (0 : ℂ) ρ) :=
    ⟨hH_diff.mono (ball_subset_ball hρ_lt1.le),
      hH_diff.continuousOn.mono
        (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ_lt1))⟩
  have hfront : ∀ w ∈ frontier (ball (0 : ℂ) ρ), ‖H w‖ ≤ Real.sqrt ε := fun w hw ↦ by
    have hw_norm : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw)
    set ζ : ℂ := ((ρ⁻¹ : ℝ) : ℂ) * w
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le),
        hw_norm, inv_mul_cancel₀ hρ_pos.ne']
    have hdist : dist w ζ < δ := by
      rw [dist_eq_norm, show w - ζ = ((1 - ρ⁻¹ : ℝ) : ℂ) * w by simp [ζ]; ring,
        norm_mul, Complex.norm_real, hw_norm, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hρ_pos).mpr hρ_lt1.le)),
        neg_sub, sub_mul, inv_mul_cancel₀ hρ_pos.ne', one_mul]
      exact h1mρ_lt
    have hφw_lt : φ w < ε := by
      have h := huc w (mem_closedBall_zero_iff.mpr (hw_norm.le.trans hρ_lt1.le))
        ζ (mem_closedBall_zero_iff.mpr hζ_norm.le) hdist
      simp only [φ, norm_blaschkeExtremal_eq_one_of_mem_sphere ht0 ht1 hζ_norm, one_pow,
        sub_self, Real.dist_eq, sub_zero] at h
      exact (le_abs_self (φ w)).trans_lt h
    exact Real.le_sqrt_of_sq_le ((hH_bd w (by rwa [mem_ball_zero_iff, hw_norm])).trans hφw_lt.le)
  have hHz_le := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hH_dcl hfront
    (subset_closure (mem_ball_zero_iff.mpr hz_lt_ρ))
  have hsq : ‖H z‖ ^ 2 ≤ ε := by
    have := mul_self_le_mul_self (norm_nonneg (H z)) hHz_le
    rwa [← sq, Real.mul_self_sqrt hε.le] at this
  have hpos : 0 < ‖H z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hHz)
  dsimp only [ε] at hsq
  linarith

/-- **Theorem `th:holomorphic-main` (complete equality characterization, `main.tex:80-95`,
proof `main.tex:454-579`)**: at `ζ = 1`, a holomorphic disk `F : 𝔻 → 𝔹_m` with angular derivative
`d` and boundary value `u ∈ ∂𝔹_m` attains equality in `holomorphic_boundary_schwarz` if and only
if `F 0 = r • u` and `F = holomorphicExtremal u r t` on `𝔻` for some `r ∈ [0, 1)` and `t ∈ [0, 1]`.
-/
theorem holomorphic_boundary_schwarz_eq_iff {m : ℕ} {F : ℂ → EuclideanSpace ℂ (Fin m)}
    {u d : EuclideanSpace ℂ (Fin m)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1))
    (hderiv : HasAngularDerivAtVec F 1 u d) :
    ‖d‖ = 2 * (1 - ‖F 0‖) ^ 2 / (1 - ‖F 0‖ ^ 2 + ‖deriv F 0‖) ↔
      ∃ r t : ℝ, 0 ≤ r ∧ r < 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ F 0 = (r : ℂ) • u ∧
        ∀ z ∈ ball (0 : ℂ) 1, F z = holomorphicExtremal u r t z := by
  obtain ⟨_, hu, _⟩ := hasAngularDerivAtVec_iff.mp hderiv
  constructor
  · intro heq
    set a : EuclideanSpace ℂ (Fin m) := F 0
    set r : ℝ := ‖a‖
    have hr0 : 0 ≤ r := norm_nonneg a
    have hr1 : r < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hd_ne : d ≠ 0 := norm_pos_iff.mp (by rw [heq]; positivity)
    obtain ⟨hG_diff, hG_maps, hG0, hG_deriv, hstep1, hstep2, hstep3⟩ :=
      unitBallMobius_comp_boundary_chain hF hmaps hderiv
    let G : ℂ → EuclideanSpace ℂ (Fin m) := Complex.unitBallMobius (F 0) ∘ F
    let dG : EuclideanSpace ℂ (Fin m) := fderiv ℂ (Complex.unitBallMobius (F 0)) u d
    have hclose : (1 + r) / (1 - r) * ‖d‖ = 2 * (1 - r ^ 2) / (1 - r ^ 2 + ‖deriv F 0‖) := by
      rw [heq]; have hden : 1 - r ^ 2 + ‖deriv F 0‖ ≠ 0 := by positivity
      field_simp [h1r.ne', hden]; ring
    have hdG_op : ‖dG‖ = (1 + r) / (1 - r) * ‖d‖ := le_antisymm hstep3 (by linarith)
    have hdG_cent : ‖dG‖ = 2 / (1 + ‖deriv G 0‖) := le_antisymm (by linarith) hstep2
    have ha_align : a = (r : ℂ) • u :=
      eq_norm_smul_of_norm_fderiv_unitBallMobius_apply_eq hr1 hu hd_ne hdG_op
    let v : EuclideanSpace ℂ (Fin m) := Complex.unitBallMobius (F 0) u
    have hv_eq : v = -u := by
      calc v = Complex.unitBallMobius ((r : ℂ) • u) ((1 : ℂ) • u) := by simp [v, ← ha_align, a]
        _ = (((r : ℂ) - 1) / (1 - (r : ℂ) * 1)) • u := unitBallMobius_smul_unit hu r 1
        _ = -u := by
          have hne : (1 : ℂ) - (r : ℂ) ≠ 0 := by
            simpa using Complex.ofReal_ne_zero.mpr h1r.ne'
          rw [mul_one, show ((r : ℂ) - 1) / (1 - (r : ℂ)) = -1 by field_simp [hne]; ring,
            neg_one_smul]
    have hv_norm : ‖v‖ = 1 := by rw [hv_eq, norm_neg, hu]
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
    let g : ℂ → ℂ := fun z ↦ ⟪v, G z⟫_ℂ
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
      (innerSL ℂ v).differentiable.comp_differentiableOn hG_diff
    have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff]
      exact (norm_inner_le_norm v (G z)).trans_lt (by
        simpa [G, hv_norm] using mem_ball_zero_iff.mp (hG_maps hz))
    have hg0 : g 0 = 0 := by simp [g, G, Complex.unitBallMobius_self]
    have hg_deriv : Complex.HasAngularDerivAt g 1 1 ⟪v, dG⟫_ℂ := hG_deriv.inner_right hvv
    have hG_at0 :=
      (hG_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hg_at0 : HasDerivAt g ⟪v, deriv G 0⟫_ℂ 0 :=
      (innerSL ℂ v).hasFDerivAt.comp_hasDerivAt 0 hG_at0
    have hg0_le : ‖deriv g 0‖ ≤ ‖deriv G 0‖ := by
      rw [hg_at0.deriv]; simpa [hv_norm] using norm_inner_le_norm v (deriv G 0)
    have hg1_le : ‖⟪v, dG⟫_ℂ‖ ≤ ‖dG‖ := by simpa [hv_norm] using norm_inner_le_norm v dG
    have hg_eq : ‖⟪v, dG⟫_ℂ‖ = 2 / (1 + ‖deriv g 0‖) := le_antisymm
      (hg1_le.trans (hdG_cent.le.trans
        (div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith))))
      (scalar_centered_boundary_bound hg_diff hg_maps hg0 hg_deriv)
    obtain ⟨t, ht0, ht1, hg_bl⟩ :
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, g z = blaschkeExtremal t z := by
      rcases scalar_boundary_schwarz_equality hg_diff hg_maps hg0 hg_deriv hg_eq with hid |
        ⟨t, ht0, ht1, hbl⟩
      · exact ⟨1, zero_le_one, le_rfl, fun z hz ↦ by simp [hid z hz]⟩
      · exact ⟨t, ht0, ht1.le, fun z hz ↦ by
          rw [hbl z hz, blaschkeExtremal_of_ne_one ht1.ne, mul_div_assoc]⟩
    let H : ℂ → EuclideanSpace ℂ (Fin m) := fun z ↦ G z - g z • v
    have hH_bd : ∀ w ∈ ball (0 : ℂ) 1, ‖H w‖ ^ 2 ≤ 1 - ‖blaschkeExtremal t w‖ ^ 2 := fun w hw ↦ by
      have horth_v : ⟪v, H w⟫_ℂ = 0 := by simp [H, g, inner_sub_right, inner_smul_right, hv_norm]
      have horth : ⟪g w • v, H w⟫_ℂ = 0 := by rw [inner_smul_left, horth_v, mul_zero]
      have hpyth : ‖G w‖ ^ 2 = ‖g w • v‖ ^ 2 + ‖H w‖ ^ 2 := by
        have h := @norm_add_sq ℂ _ _ _ _ (g w • v) (H w)
        rw [show g w • v + H w = G w by simp [H], horth, map_zero, mul_zero, add_zero] at h
        nlinarith [sq ‖G w‖, sq ‖g w • v‖, sq ‖H w‖]
      have hGw_lt : ‖G w‖ < 1 := mem_ball_zero_iff.mp (hG_maps hw)
      rw [show ‖g w • v‖ = ‖blaschkeExtremal t w‖ by
        rw [norm_smul, hv_norm, mul_one, hg_bl w hw]] at hpyth
      nlinarith [norm_nonneg (G w)]
    have hH_zero : ∀ z ∈ ball (0 : ℂ) 1, H z = 0 := eq_zero_of_norm_sq_le_one_sub_blaschke ht0 ht1
      (hG_diff.sub (hg_diff.smul_const v)) hH_bd
    refine ⟨r, t, hr0, hr1, ht0, ht1, ha_align, fun z hz ↦ ?_⟩
    have hGz : G z = (-(blaschkeExtremal t z)) • u := by
      rw [sub_eq_zero.mp (hH_zero z hz), hg_bl z hz, hv_eq, smul_neg, neg_smul]
    calc F z = Complex.unitBallMobius a (G z) :=
        (Complex.unitBallMobius_unitBallMobius
          (hmaps (mem_ball_self one_pos)) (hmaps hz)).symm
      _ = Complex.unitBallMobius ((r : ℂ) • u) ((-(blaschkeExtremal t z)) • u) := by
        rw [ha_align, hGz]
      _ = holomorphicExtremal u r t z := by
        rw [unitBallMobius_smul_unit hu r (-(blaschkeExtremal t z)), sub_neg_eq_add, mul_neg,
          sub_neg_eq_add, holomorphicExtremal_def]
  · rintro ⟨r, t, hr0, hr1, ht0, ht1, _, hFeq⟩
    obtain ⟨_, _, _, _, hang, heq_ext⟩ :=
      holomorphic_boundary_schwarz_sharp (mem_sphere_zero_iff_norm.mpr hu) hr0 hr1 ht0 ht1
    rw [hasAngularDerivAtVec_unique_deriv hderiv (hasAngularDerivAtVec_congr_on_ball hFeq hang),
      Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hFeq),
      hFeq 0 (mem_ball_self one_pos)]
    exact heq_ext

/-! ### Section 4: Explicit Noncentered Bounds (`rem:explicit-noncentered`) -/

private lemma norm_deriv_zero_le_norm_fderiv_unitBallMobius_zero {m : ℕ}
    {F : ℂ → EuclideanSpace ℂ (Fin m)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1)) :
    ‖deriv F 0‖ ≤ ‖fderiv ℂ (Complex.unitBallMobius (F 0)) 0‖ := by
  set a := F 0
  have ha_ball : a ∈ ball (0 : EuclideanSpace ℂ (Fin m)) 1 := hmaps (mem_ball_self one_pos)
  set G := Complex.unitBallMobius a ∘ F
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) :=
    (Complex.differentiableOn_unitBallMobius ha_ball).comp hF hmaps
  have hG0_le : ‖deriv G 0‖ ≤ 1 := Complex.norm_deriv_le_one_of_mapsTo_ball hG_diff
    (fun z hz ↦ by
      rw [show G 0 = 0 from Complex.unitBallMobius_self a]
      exact ball_subset_closedBall (Complex.mapsTo_unitBallMobius ha_ball (hmaps hz))) one_pos
  have hG_at0 :=
    (hG_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hφ_0 :
      HasFDerivAt (Complex.unitBallMobius a) (fderiv ℂ (Complex.unitBallMobius a) 0) (G 0) := by
    rw [show G 0 = 0 from Complex.unitBallMobius_self a]
    exact (hasFDerivAt_unitBallMobius (a := a) (w := 0) (by simp)).differentiableAt.hasFDerivAt
  have hev : F =ᶠ[𝓝 (0 : ℂ)] Complex.unitBallMobius a ∘ G := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact (Complex.unitBallMobius_unitBallMobius ha_ball (hmaps hz)).symm
  rw [hev.deriv_eq, (hφ_0.comp_hasDerivAt 0 hG_at0).deriv]
  exact ((fderiv ℂ (Complex.unitBallMobius a) 0).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left hG0_le (norm_nonneg _)).trans_eq (mul_one _))

/-- **Remark `rem:explicit-noncentered` (`main.tex:594`)**: for any holomorphic disk `F : 𝔻 → 𝔹_m`,
`‖F'(0)‖ ≤ √(1 - ‖F(0)‖²)`. -/
theorem norm_deriv_zero_le_sqrt_one_sub {m : ℕ} {F : ℂ → EuclideanSpace ℂ (Fin m)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1)) :
    ‖deriv F 0‖ ≤ Real.sqrt (1 - ‖F 0‖ ^ 2) :=
  (norm_deriv_zero_le_norm_fderiv_unitBallMobius_zero hF hmaps).trans
    (norm_fderiv_unitBallMobius_zero_le (mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))))

/-- **Remark `rem:explicit-noncentered` (`main.tex:594`)**: in dimension `m = 1`, any holomorphic
disk `F : 𝔻 → 𝔹₁` satisfies the sharper Schwarz–Pick bound `‖F'(0)‖ ≤ 1 - ‖F(0)‖²`. -/
theorem norm_deriv_zero_le_one_sub_sq_dim_one {F : ℂ → EuclideanSpace ℂ (Fin 1)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1)) :
    ‖deriv F 0‖ ≤ 1 - ‖F 0‖ ^ 2 :=
  (norm_deriv_zero_le_norm_fderiv_unitBallMobius_zero hF hmaps).trans_eq
    (norm_fderiv_unitBallMobius_zero_eq_of_eq_one rfl
      (mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))))

/-- **Remark `rem:explicit-noncentered` (`main.tex:595-600`)**: explicit center-only boundary lower
bound `2 (1 - ‖F(0)‖)² / (1 - ‖F(0)‖² + √(1 - ‖F(0)‖²)) ≤ ‖F'(ζ)‖` for holomorphic disks in `𝔹_m`.
-/
theorem holomorphic_boundary_explicit_bound {m : ℕ} {F : ℂ → EuclideanSpace ℂ (Fin m)}
    {ζ : ℂ} {u d : EuclideanSpace ℂ (Fin m)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1))
    (hderiv : HasAngularDerivAtVec F ζ u d) :
    2 * (1 - ‖F 0‖) ^ 2 / (1 - ‖F 0‖ ^ 2 + Real.sqrt (1 - ‖F 0‖ ^ 2)) ≤ ‖d‖ := by
  have ha : ‖F 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have h1a2 : 0 < 1 - ‖F 0‖ ^ 2 := by nlinarith [norm_nonneg (F 0)]
  have hder := norm_deriv_zero_le_sqrt_one_sub hF hmaps
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans
    (holomorphic_boundary_schwarz hF hmaps hderiv)

/-- **Remark `rem:explicit-noncentered` (`main.tex:601-604`, `m = 1` version)**: in dimension
`m = 1`, `(1 - ‖F(0)‖) / (1 + ‖F(0)‖) ≤ ‖F'(ζ)‖`. -/
theorem holomorphic_boundary_explicit_bound_dim_one {F : ℂ → EuclideanSpace ℂ (Fin 1)}
    {ζ : ℂ} {u d : EuclideanSpace ℂ (Fin 1)}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hmaps : MapsTo F (ball 0 1) (ball 0 1))
    (hderiv : HasAngularDerivAtVec F ζ u d) :
    (1 - ‖F 0‖) / (1 + ‖F 0‖) ≤ ‖d‖ := by
  have ha : ‖F 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have h1a2 : 0 < 1 - ‖F 0‖ ^ 2 := by nlinarith [norm_nonneg (F 0)]
  have h1pa : 0 < 1 + ‖F 0‖ := by linarith [norm_nonneg (F 0)]
  have hder := norm_deriv_zero_le_one_sub_sq_dim_one hF hmaps
  rw [show (1 - ‖F 0‖) / (1 + ‖F 0‖) = 2 * (1 - ‖F 0‖) ^ 2 / (1 - ‖F 0‖ ^ 2 + (1 - ‖F 0‖ ^ 2))
    by field_simp [h1pa.ne', h1a2.ne']; ring]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans
    (holomorphic_boundary_schwarz hF hmaps hderiv)

/-- **Remark `rem:explicit-noncentered` (`main.tex:601-604`, scalar version)**: for any holomorphic
self-map `f : 𝔻 → 𝔻` with finite angular derivative `d` at `ζ ∈ ∂𝔻`,
`(1 - ‖f 0‖) / (1 + ‖f 0‖) ≤ ‖d‖`. -/
theorem holomorphic_boundary_explicit_bound_scalar {f : ℂ → ℂ} {ζ u d : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hderiv : Complex.HasAngularDerivAt f ζ u d) :
    (1 - ‖f 0‖) / (1 + ‖f 0‖) ≤ ‖d‖ := by
  have hu : ‖u‖ = 1 := (Complex.hasAngularDerivAt_iff.mp hderiv).2.1
  simpa [Function.comp_apply, norm_toFinOne] using holomorphic_boundary_explicit_bound_dim_one
    (toFinOne.differentiable.comp_differentiableOn hf)
    (fun z hz ↦ by simpa [mem_ball_zero_iff, norm_toFinOne] using mem_ball_zero_iff.mp (hmaps hz))
    ((hasAngularDerivAtVec_iff_complex.mpr hderiv).comp_hasFDerivAt
      toFinOne.hasFDerivAt (by rw [norm_toFinOne, hu]))

/-! ### Section 5: Intended-Domain Non-Vacuity Witness -/

/-- Explicit non-degenerate extremal holomorphic disk in `ℂ²` (`r = 1/2`, `t = 1/2`, `u = e₀`)
satisfying all hypotheses of `holomorphic_boundary_schwarz` and attaining exact equality
`‖F'(1)‖ = 4 / 9`. -/
theorem witness_holomorphic_main_dim_two :
    let u : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    let F := holomorphicExtremal u (1 / 2) (1 / 2)
    let d : EuclideanSpace ℂ (Fin 2) := ((4 / 9 : ℝ) : ℂ) • u
    DifferentiableOn ℂ F (ball 0 1) ∧ MapsTo F (ball 0 1) (ball 0 1) ∧
      HasAngularDerivAtVec F 1 u d ∧ ‖F 0‖ = 1 / 2 ∧ ‖deriv F 0‖ = 3 / 8 ∧ ‖d‖ = 4 / 9 ∧
      ‖d‖ = 2 * (1 - ‖F 0‖) ^ 2 / (1 - ‖F 0‖ ^ 2 + ‖deriv F 0‖) := by
  intro u F d
  have hu : u ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by simp [u]
  obtain ⟨hdiff, hmaps, hF0, hder0, hang, heq⟩ :=
    holomorphic_boundary_schwarz_sharp hu (r := 1 / 2) (t := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd_eq : ((((1 - (1 / 2 : ℝ)) / (1 + 1 / 2)) * (2 / (1 + 1 / 2)) : ℝ) : ℂ) • u = d := by
    dsimp only [d]; congr 1; norm_num
  rw [hd_eq] at hang heq
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  refine ⟨hdiff, hmaps, hang, ?_, ?_, ?_, heq⟩
  · dsimp only [F]; rw [hF0, norm_smul, hu_norm, mul_one]; norm_num
  · dsimp only [F]; linarith
  · dsimp only [d]; rw [norm_smul, hu_norm, mul_one]; norm_num

end Papers.arxiv_2509_09471
