module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González del Pino, Manuel Jesús
   Castro Díaz, Jorge Macías Sánchez, "Asymptotically well-balanced geostrophic reconstruction
   finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates",
   arXiv:2510.16002 (v1), https://arxiv.org/abs/2510.16002. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16002.MeshCoupledMUSCLBase
public import Papers.arxiv_2510_16002.ThirdOrderPerturbation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# End-to-End Four-Edge Mesh-Coupled Second-Order MUSCL Asymptotic Well-Balancing

This module proves uniform single-cell accuracy for `musclAwb2WbRec`, exact $\epsilon = 0$
evaluation, the end-to-end 4-edge genuine-neighbor second-order MUSCL theorem
`awbOrder2_endToEnd_muscl_meshCoupled_isBigO` under mesh-Rossby coupling `meshCoupledCell`, and
a joint Earth mid-latitude witness `awbOrder2_muscl_meshCoupled_earth_midlat_witness`.

## Main declarations

- `musclAwb2_cell_approx`: Uniform single-cell $\mathcal{O}(|\epsilon|^3)$ value and
  $\mathcal{O}(|\epsilon|^2)$ gradient accuracy for `musclAwb2WbRec`.
- `awbOrder2_endToEnd_muscl_meshCoupled_isBigO_within`: End-to-end $\mathcal{O}(\epsilon^2)$
  residual on `nhdsWithin 0 {0}ᶜ`.
- `awbOrder2_endToEnd_muscl_meshCoupled_isBigO`: Full `nhds 0` end-to-end 4-edge mesh-coupled
  MUSCL asymptotic well-balancing theorem.
- `awbOrder2_muscl_meshCoupled_earth_midlat_witness`: Joint intended-domain Earth mid-latitude
  witness.

## Source correspondence

- `review1_ex_article.tex`: Sections 4.2.1, 4.2.2, and 4.2.4 (Theorem 1).
-/

public section

namespace Papers.arxiv_2510_16002

open NumericalAnalysis.FiniteVolume
open scoped Matrix

private lemma fin3_ext' {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma midpointCellRule_applyOn_eq' (d : CartesianCell2D) (f : ℝ × ℝ → ℝ) :
    midpointCellRule.applyOn d f = f (d.θc, d.φc) := by
  rw [CellQuadRule.applyOn_def, Fin.sum_univ_one, midpointCellRule_weights,
    cellQuadPoint_midpoint, one_smul]

private lemma neighborCell_center_dist' (c : CartesianCell2D) (dir : NeighborDir) :
    |(neighborCell c dir).θc - c.θc| ≤ c.dθ ∧ |(neighborCell c dir).φc - c.φc| ≤ c.dφ ∧
      (neighborCell c dir).dθ = c.dθ ∧ (neighborCell c dir).dφ = c.dφ := by
  cases dir <;> simp [c.hdθ.le, c.hdφ.le, abs_of_pos c.hdθ, abs_of_pos c.hdφ]

private lemma edgeMidpoint_dist' (c : CartesianCell2D) (dir : NeighborDir) :
    let γ := edgeMidpoint c dir
    |γ.1 - c.θc| ≤ c.dθ ∧ |γ.2 - c.φc| ≤ c.dφ ∧
      |γ.1 - (neighborCell c dir).θc| ≤ (neighborCell c dir).dθ ∧
      |γ.2 - (neighborCell c dir).φc| ≤ (neighborCell c dir).dφ := by
  cases dir <;>
    simp only [edgeMidpoint_north, edgeMidpoint_west, edgeMidpoint_east, edgeMidpoint_south,
      neighborCell_north, neighborCell_west, neighborCell_east, neighborCell_south,
      θLeft_def, θRight_def, φBottom_def, φTop_def, sub_self, abs_zero] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
    | exact c.hdθ.le
    | exact c.hdφ.le
    | (rw [abs_le]; constructor <;> linarith [c.hdθ])
    | (rw [abs_le]; constructor <;> linarith [c.hdφ])

private lemma awbHeight2_differentiableAt_theta (P : SphericalParams)
    (hi ε u0 u1 u2 v0 v1 θi φi θ φ : ℝ) :
    DifferentiableAt ℝ (fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' φ) θ := by
  have heq : (fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' φ) =
      fun θ' ↦ hi - (P.R * coriolisParam P.Ω φi / P.g) *
        ((ε * u0) * (φ - φi) + (ε * u2 / 2) * (φ - φi) ^ 2 - (ε * v0) * (θ' - θi) -
          (ε * v1 / 2) * (θ' - θi) ^ 2 + (ε * u1) * (θ' - θi) * (φ - φi)) := by
    ext θ'; rw [awbHeight2_def, localEta2_def]
  rw [heq]; fun_prop

private lemma awbHeight2_differentiableAt_phi (P : SphericalParams)
    (hi ε u0 u1 u2 v0 v1 θi φi θ φ : ℝ) :
    DifferentiableAt ℝ (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ := by
  have heq : (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') =
      fun φ' ↦ hi - (P.R * coriolisParam P.Ω φi / P.g) *
        ((ε * u0) * (φ' - φi) + (ε * u2 / 2) * (φ' - φi) ^ 2 - (ε * v0) * (θ - θi) -
          (ε * v1 / 2) * (θ - θi) ^ 2 + (ε * u1) * (θ - θi) * (φ' - φi)) := by
    ext φ'; rw [awbHeight2_def, localEta2_def]
  rw [heq]; fun_prop

private lemma minmodSlope_pair_bound (dθ dφ cLo Bfl r : ℝ)
    (hdθ : 0 < dθ) (hdφ : 0 < dφ) (hcLo : 0 < cLo) (hr : 0 < r) (hBfl : 0 ≤ Bfl)
    (hdθ_ge : cLo * r ≤ dθ) (hdφ_ge : cLo * r ≤ dφ)
    (f : Fin 5 → ℝ) (hf : ∀ k, |f k| ≤ Bfl * r ^ 3) :
    |minmodSlope dθ (f 2) (f 0) (f 3)| ≤ (2 * Bfl / cLo) * r ^ 2 ∧
    |minmodSlope dφ (f 4) (f 0) (f 1)| ≤ (2 * Bfl / cLo) * r ^ 2 := by
  have h1 : |minmodSlope dθ (f 2) (f 0) (f 3)| ≤ (2 * Bfl / cLo) * r ^ 2 := by
    rw [minmodSlope_def]
    calc |minmod ((f 0 - f 2) / dθ) ((f 3 - f 0) / dθ)|
        ≤ |(f 0 - f 2) / dθ| := abs_minmod_le_left _ _
      _ = |f 0 - f 2| / dθ := by rw [abs_div, abs_of_pos hdθ]
      _ ≤ (2 * (Bfl * r ^ 3)) / (cLo * r) := by
          refine div_le_div₀ (by positivity) ?_ (mul_pos hcLo hr) hdθ_ge
          exact (abs_sub _ _).trans (by linarith [hf 0, hf 2])
      _ = (2 * Bfl / cLo) * r ^ 2 := by field_simp [hr.ne']
  have h2 : |minmodSlope dφ (f 4) (f 0) (f 1)| ≤ (2 * Bfl / cLo) * r ^ 2 := by
    rw [minmodSlope_def]
    calc |minmod ((f 0 - f 4) / dφ) ((f 1 - f 0) / dφ)|
        ≤ |(f 0 - f 4) / dφ| := abs_minmod_le_left _ _
      _ = |f 0 - f 4| / dφ := by rw [abs_div, abs_of_pos hdφ]
      _ ≤ (2 * (Bfl * r ^ 3)) / (cLo * r) := by
          refine div_le_div₀ (by positivity) ?_ (mul_pos hcLo hr) hdφ_ge
          exact (abs_sub _ _).trans (by linarith [hf 0, hf 4])
      _ = (2 * Bfl / cLo) * r ^ 2 := by field_simp [hr.ne']
  exact ⟨h1, h2⟩

private lemma musclRecon2D_bound_of_fl (d : CartesianCell2D) (cLo C0 Bfl r : ℝ)
    (hcLo : 0 < cLo) (_hC0 : 0 ≤ C0) (hr : 0 < r) (hBfl : 0 ≤ Bfl)
    (hdθ_ge : cLo * r ≤ d.dθ) (hdφ_ge : cLo * r ≤ d.dφ)
    (hdθ_le : d.dθ ≤ C0 * r) (hdφ_le : d.dφ ≤ C0 * r)
    (f : Fin 5 → ℝ) (hf : ∀ k, |f k| ≤ Bfl * r ^ 3)
    (x : ℝ × ℝ) (hx1 : |x.1 - d.θc| ≤ d.dθ) (hx2 : |x.2 - d.φc| ≤ d.dφ) :
    |musclRecon2D d.θc d.φc d.dθ d.dφ x f| ≤ (Bfl + 2 * (2 * Bfl / cLo) * C0) * r ^ 3 := by
  obtain ⟨hs1, hs2⟩ :=
    minmodSlope_pair_bound d.dθ d.dφ cLo Bfl r d.hdθ d.hdφ hcLo hr hBfl hdθ_ge hdφ_ge f hf
  rw [musclRecon2D_def]
  have ht := (abs_add_le (f 0 + minmodSlope d.dθ (f 2) (f 0) (f 3) * (x.1 - d.θc))
    (minmodSlope d.dφ (f 4) (f 0) (f 1) * (x.2 - d.φc))).trans
    (add_le_add (abs_add_le (f 0) (minmodSlope d.dθ (f 2) (f 0) (f 3) * (x.1 - d.θc))) le_rfl)
  rw [abs_mul, abs_mul] at ht
  have b1 : |minmodSlope d.dθ (f 2) (f 0) (f 3)| * |x.1 - d.θc| ≤
      ((2 * Bfl / cLo) * r ^ 2) * (C0 * r) :=
    mul_le_mul hs1 (hx1.trans hdθ_le) (abs_nonneg _) (by positivity)
  have b2 : |minmodSlope d.dφ (f 4) (f 0) (f 1)| * |x.2 - d.φc| ≤
      ((2 * Bfl / cLo) * r ^ 2) * (C0 * r) :=
    mul_le_mul hs2 (hx2.trans hdφ_le) (abs_nonneg _) (by positivity)
  calc |f 0 + minmodSlope d.dθ (f 2) (f 0) (f 3) * (x.1 - d.θc) +
        minmodSlope d.dφ (f 4) (f 0) (f 1) * (x.2 - d.φc)|
      ≤ Bfl * r ^ 3 + ((2 * Bfl / cLo) * r ^ 2) * (C0 * r) +
          ((2 * Bfl / cLo) * r ^ 2) * (C0 * r) := by linarith [hf 0]
    _ = (Bfl + 2 * (2 * Bfl / cLo) * C0) * r ^ 3 := by ring

private lemma awb2_pt_box (P : SphericalParams)
    (θi φi cθ cφ hi : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (u0 u1 u2 v0 v1 : ℝ) (ε : ℝ) (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1)
    (hεσ : |ε| ≤ sigmaCoord φi / (4 * max cθ cφ))
    (hεη : |ε| ≤ hi / (2 * ((P.R * (2 * |P.Ω|) / P.g) *
      (|u0| * (2 * max cθ cφ) + (|u2| / 2) * (2 * max cθ cφ) ^ 2 +
        |v0| * (2 * max cθ cφ) + (|v1| / 2) * (2 * max cθ cφ) ^ 2 +
        |u1| * (2 * max cθ cφ) * (2 * max cθ cφ)) + 1)))
    (d : CartesianCell2D)
    (hdθ : d.dθ = (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ)
    (hdφ : d.dφ = (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ)
    (hd_cθ : |d.θc - θi| ≤ (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ)
    (hd_cφ : |d.φc - φi| ≤ (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ)
    (y : ℝ × ℝ) (hy1 : |y.1 - d.θc| ≤ d.dθ) (hy2 : |y.2 - d.φc| ≤ d.dφ) :
    let C0 := max cθ cφ
    let Mv := |u0| + |v0| + (2 * |u1| + |u2| + |v1|) * (2 * C0)
    sigmaCoord φi / 2 ≤ sigmaCoord y.2 ∧ sigmaCoord y.2 ≤ 1 ∧
    |awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 - hi| ≤ hi / 2 ∧
    hi / 2 ≤ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 ∧
    awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 ≤ (3 / 2) * hi ∧
    |awbVelTheta2 ε u0 u1 u2 θi φi y.1 y.2| ≤ Mv * |ε| ∧
    |awbSigmaVelPhi2 ε v0 v1 u1 θi φi y.1 y.2| ≤ Mv * |ε| := by
  let C0 := max cθ cφ
  let Mv : ℝ := |u0| + |v0| + (2 * |u1| + |u2| + |v1|) * (2 * C0)
  let Mη : ℝ := (P.R * (2 * |P.Ω|) / P.g) *
    (|u0| * (2 * C0) + (|u2| / 2) * (2 * C0) ^ 2 + |v0| * (2 * C0) +
      (|v1| / 2) * (2 * C0) ^ 2 + |u1| * (2 * C0) * (2 * C0))
  have hC0 : 0 < C0 := hcθ.trans_le (le_max_left _ _)
  have hMη : 0 ≤ Mη := by have := P.hR; have := P.hg; positivity
  have hdθ_le_C0 : d.dθ ≤ C0 * |ε| :=
    (hdθ.trans (meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0)).symm ▸
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have hdφ_le_C0 : d.dφ ≤ C0 * |ε| :=
    (hdφ.trans (meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0)).symm ▸
      mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  have hy1_i : |y.1 - θi| ≤ 2 * C0 * |ε| := by
    have h1 : |y.1 - θi| ≤ |y.1 - d.θc| + |d.θc - θi| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (y.1 - d.θc) (d.θc - θi)
    linarith [hdθ]
  have hy2_i : |y.2 - φi| ≤ 2 * C0 * |ε| := by
    have h2 : |y.2 - φi| ≤ |y.2 - d.φc| + |d.φc - φi| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (y.2 - d.φc) (d.φc - φi)
    linarith [hdφ]
  have hσ_sub : |sigmaCoord y.2 - sigmaCoord φi| ≤ sigmaCoord φi / 2 := by
    calc |sigmaCoord y.2 - sigmaCoord φi| ≤ |y.2 - φi| := by
          rw [sigmaCoord_def, sigmaCoord_def]; exact Real.abs_cos_sub_cos_le _ _
      _ ≤ 2 * C0 * |ε| := hy2_i
      _ ≤ 2 * C0 * (sigmaCoord φi / (4 * C0)) := mul_le_mul_of_nonneg_left hεσ (by positivity)
      _ = sigmaCoord φi / 2 := by field_simp; ring
  have hσ_lo : sigmaCoord φi / 2 ≤ sigmaCoord y.2 := by linarith [(abs_le.mp hσ_sub).1]
  have hσ_hi : sigmaCoord y.2 ≤ 1 := by rw [sigmaCoord_def]; exact Real.cos_le_one _
  have hy1_r : |y.1 - θi| ≤ 2 * C0 :=
    hy1_i.trans ((mul_le_mul_of_nonneg_left hε1 (by positivity)).trans_eq (mul_one _))
  have hy2_r : |y.2 - φi| ≤ 2 * C0 :=
    hy2_i.trans ((mul_le_mul_of_nonneg_left hε1 (by positivity)).trans_eq (mul_one _))
  have hη_b : |awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 - hi| ≤ Mη * |ε| := by
    rw [awbHeight2_eq_add_eps, add_sub_cancel_left, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [localEta2_def, zero_sub, abs_neg, abs_mul, abs_div, abs_of_pos P.hg, abs_mul,
      abs_of_pos P.hR]
    refine mul_le_mul ?_ ?_ (abs_nonneg _)
      (div_nonneg (mul_nonneg P.hR.le (mul_nonneg two_pos.le (abs_nonneg P.Ω))) P.hg.le)
    · rw [coriolisParam_def, abs_mul, abs_mul, abs_of_pos two_pos]
      have hs : 2 * |P.Ω| * |Real.sin φi| ≤ 2 * |P.Ω| :=
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
          (mul_nonneg two_pos.le (abs_nonneg P.Ω))).trans_eq (mul_one _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs P.hR.le) P.hg.le
    · have ht1 := abs_add_le (u0 * (y.2 - φi) + u2 / 2 * (y.2 - φi) ^ 2 -
        v0 * (y.1 - θi) - v1 / 2 * (y.1 - θi) ^ 2) (u1 * (y.1 - θi) * (y.2 - φi))
      have ht2 := abs_sub (u0 * (y.2 - φi) + u2 / 2 * (y.2 - φi) ^ 2 -
        v0 * (y.1 - θi)) (v1 / 2 * (y.1 - θi) ^ 2)
      have ht3 := abs_sub (u0 * (y.2 - φi) + u2 / 2 * (y.2 - φi) ^ 2) (v0 * (y.1 - θi))
      have ht4 := abs_add_le (u0 * (y.2 - φi)) (u2 / 2 * (y.2 - φi) ^ 2)
      have ha1 : |u0 * (y.2 - φi)| ≤ |u0| * (2 * C0) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy2_r (abs_nonneg u0)
      have ha2 : |u2 / 2 * (y.2 - φi) ^ 2| ≤ |u2| / 2 * (2 * C0) ^ 2 := by
        rw [abs_mul, abs_div, abs_two, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy2_r 2)
          (div_nonneg (abs_nonneg u2) two_pos.le)
      have ha3 : |v0 * (y.1 - θi)| ≤ |v0| * (2 * C0) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy1_r (abs_nonneg v0)
      have ha4 : |v1 / 2 * (y.1 - θi) ^ 2| ≤ |v1| / 2 * (2 * C0) ^ 2 := by
        rw [abs_mul, abs_div, abs_two, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy1_r 2)
          (div_nonneg (abs_nonneg v1) two_pos.le)
      have ha5 : |u1 * (y.1 - θi) * (y.2 - φi)| ≤ |u1| * (2 * C0) * (2 * C0) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hy1_r (abs_nonneg u1)) hy2_r
          (abs_nonneg _) (mul_nonneg (abs_nonneg u1) (mul_nonneg two_pos.le hC0.le))
      linarith
  have hη_half : |awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 - hi| ≤ hi / 2 := by
    calc _ ≤ Mη * |ε| := hη_b
      _ ≤ (Mη + 1) * |ε| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (Mη + 1) * (hi / (2 * (Mη + 1))) :=
        mul_le_mul_of_nonneg_left hεη (add_nonneg hMη zero_le_one)
      _ = hi / 2 := by field_simp
  have hu_b : |awbVelTheta2 ε u0 u1 u2 θi φi y.1 y.2| ≤ Mv * |ε| := by
    rw [awbVelTheta2_def, localVelTheta2_def, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have ht := (abs_add_le (u0 + u1 * (y.1 - θi)) (u2 * (y.2 - φi))).trans
      (add_le_add (abs_add_le u0 (u1 * (y.1 - θi))) le_rfl)
    have hb1 : |u1 * (y.1 - θi)| ≤ |u1| * (2 * C0) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy1_r (abs_nonneg u1)
    have hb2 : |u2 * (y.2 - φi)| ≤ |u2| * (2 * C0) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy2_r (abs_nonneg u2)
    have hn1 : 0 ≤ |u1| * (2 * C0) := mul_nonneg (abs_nonneg u1) (mul_nonneg two_pos.le hC0.le)
    have hn2 : 0 ≤ |v1| * (2 * C0) := mul_nonneg (abs_nonneg v1) (mul_nonneg two_pos.le hC0.le)
    dsimp only [Mv]; linarith [abs_nonneg v0, hn1, hn2]
  have hv_b : |awbSigmaVelPhi2 ε v0 v1 u1 θi φi y.1 y.2| ≤ Mv * |ε| := by
    rw [awbSigmaVelPhi2_def, localSigmaVelPhi2_def, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have ht := (abs_sub (v0 + v1 * (y.1 - θi)) (u1 * (y.2 - φi))).trans
      (add_le_add (abs_add_le v0 (v1 * (y.1 - θi))) le_rfl)
    have hb1 : |v1 * (y.1 - θi)| ≤ |v1| * (2 * C0) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy1_r (abs_nonneg v1)
    have hb2 : |u1 * (y.2 - φi)| ≤ |u1| * (2 * C0) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy2_r (abs_nonneg u1)
    have hn1 : 0 ≤ |u1| * (2 * C0) := mul_nonneg (abs_nonneg u1) (mul_nonneg two_pos.le hC0.le)
    have hn2 : 0 ≤ |u2| * (2 * C0) := mul_nonneg (abs_nonneg u2) (mul_nonneg two_pos.le hC0.le)
    dsimp only [Mv]; linarith [abs_nonneg u0, hn1, hn2]
  exact ⟨hσ_lo, hσ_hi, hη_half, by linarith [(abs_le.mp hη_half).1],
    by linarith [(abs_le.mp hη_half).2], hu_b, hv_b⟩

private lemma awb2_delta_eta_bound (P : SphericalParams)
    (θi φi cθ cφ u0 u1 u2 v0 v1 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (ε : ℝ) (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1)
    (d : CartesianCell2D)
    (hdθ : d.dθ = (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ)
    (hdφ : d.dφ = (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ)
    (hd_cθ : |d.θc - θi| ≤ (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ)
    (hd_cφ : |d.φc - φi| ≤ (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ)
    (y : ℝ × ℝ) (hy1 : |y.1 - d.θc| ≤ d.dθ) (hy2 : |y.2 - d.φc| ≤ d.dφ) :
    let C0 := max cθ cφ
    let KΔ0 := (P.R * (2 * |P.Ω|) / P.g) * C0
    let Mpoly := (|u0| + (|u1| + |u2|) * C0) * C0 + (|u2| / 2) * C0 ^ 2 +
      (|v0| + (|v1| + |u1|) * C0) * C0 + (|v1| / 2) * C0 ^ 2 + |u1| * C0 ^ 2
    let u0' := u0 + u1 * (d.θc - θi) + u2 * (d.φc - φi)
    let v0' := v0 + v1 * (d.θc - θi) - u1 * (d.φc - φi)
    let KΔ := (P.R / P.g) * (coriolisParam P.Ω d.φc - coriolisParam P.Ω φi)
    |KΔ| ≤ KΔ0 * |ε| ∧
    |-KΔ * ε * (u0' * (y.2 - d.φc) + (u2 / 2) * (y.2 - d.φc) ^ 2 -
      v0' * (y.1 - d.θc) - (v1 / 2) * (y.1 - d.θc) ^ 2 +
      u1 * (y.1 - d.θc) * (y.2 - d.φc))| ≤ (KΔ0 * Mpoly) * |ε| ^ 3 := by
  let C0 := max cθ cφ
  let KΔ0 : ℝ := (P.R * (2 * |P.Ω|) / P.g) * C0
  let Mpoly : ℝ := (|u0| + (|u1| + |u2|) * C0) * C0 + (|u2| / 2) * C0 ^ 2 +
    (|v0| + (|v1| + |u1|) * C0) * C0 + (|v1| / 2) * C0 ^ 2 + |u1| * C0 ^ 2
  let u0' := u0 + u1 * (d.θc - θi) + u2 * (d.φc - φi)
  let v0' := v0 + v1 * (d.θc - θi) - u1 * (d.φc - φi)
  let KΔ : ℝ := (P.R / P.g) * (coriolisParam P.Ω d.φc - coriolisParam P.Ω φi)
  have hC0 : 0 < C0 := hcθ.trans_le (le_max_left _ _)
  have hKΔ0 : 0 ≤ KΔ0 := by have := P.hR; have := P.hg; positivity
  have hdθ_le_C0 : d.dθ ≤ C0 * |ε| :=
    (hdθ.trans (meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0)).symm ▸
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have hdφ_le_C0 : d.dφ ≤ C0 * |ε| :=
    (hdφ.trans (meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0)).symm ▸
      mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  have hKΔ : |KΔ| ≤ KΔ0 * |ε| := by
    have hsin : |coriolisParam P.Ω d.φc - coriolisParam P.Ω φi| ≤ 2 * |P.Ω| * |d.φc - φi| := by
      rw [coriolisParam_def, coriolisParam_def, ← mul_sub, abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by positivity)
    have hφ_le : |d.φc - φi| ≤ C0 * |ε| := hd_cφ.trans (hdφ ▸ hdφ_le_C0)
    dsimp only [KΔ, KΔ0]
    rw [abs_mul, abs_div, abs_of_pos P.hR, abs_of_pos P.hg]
    calc (P.R / P.g) * |coriolisParam P.Ω d.φc - coriolisParam P.Ω φi|
        ≤ (P.R / P.g) * (2 * |P.Ω| * (C0 * |ε|)) :=
          mul_le_mul_of_nonneg_left (hsin.trans (mul_le_mul_of_nonneg_left hφ_le (by positivity)))
            (div_nonneg P.hR.le P.hg.le)
      _ = (P.R * (2 * |P.Ω|) / P.g) * C0 * |ε| := by ring
  have hy1' : |y.1 - d.θc| ≤ C0 * |ε| := hy1.trans hdθ_le_C0
  have hy2' : |y.2 - d.φc| ≤ C0 * |ε| := hy2.trans hdφ_le_C0
  have hd1 : |d.θc - θi| ≤ C0 :=
    ((hd_cθ.trans (hdθ ▸ hdθ_le_C0)).trans
      (mul_le_mul_of_nonneg_left hε1 hC0.le)).trans_eq (mul_one _)
  have hd2 : |d.φc - φi| ≤ C0 :=
    ((hd_cφ.trans (hdφ ▸ hdφ_le_C0)).trans
      (mul_le_mul_of_nonneg_left hε1 hC0.le)).trans_eq (mul_one _)
  have hu0' : |u0'| ≤ |u0| + (|u1| + |u2|) * C0 := by
    dsimp only [u0']
    have ht := (abs_add_le (u0 + u1 * (d.θc - θi)) (u2 * (d.φc - φi))).trans
      (add_le_add (abs_add_le u0 (u1 * (d.θc - θi))) le_rfl)
    rw [abs_mul, abs_mul] at ht
    linarith [mul_le_mul_of_nonneg_left hd1 (abs_nonneg u1),
      mul_le_mul_of_nonneg_left hd2 (abs_nonneg u2)]
  have hv0' : |v0'| ≤ |v0| + (|v1| + |u1|) * C0 := by
    dsimp only [v0']
    have ht := (abs_sub (v0 + v1 * (d.θc - θi)) (u1 * (d.φc - φi))).trans
      (add_le_add (abs_add_le v0 (v1 * (d.θc - θi))) le_rfl)
    rw [abs_mul, abs_mul] at ht
    linarith [mul_le_mul_of_nonneg_left hd1 (abs_nonneg v1),
      mul_le_mul_of_nonneg_left hd2 (abs_nonneg u1)]
  have hpoly : |u0' * (y.2 - d.φc) + u2 / 2 * (y.2 - d.φc) ^ 2 -
      v0' * (y.1 - d.θc) - v1 / 2 * (y.1 - d.θc) ^ 2 + u1 * (y.1 - d.θc) * (y.2 - d.φc)| ≤
      Mpoly * |ε| := by
    have hε_sq : |ε| ^ 2 ≤ |ε| := by
      rw [sq]; exact (mul_le_mul_of_nonneg_right hε1 (abs_nonneg _)).trans_eq (one_mul _)
    have ht1 := abs_add_le (u0' * (y.2 - d.φc) + u2 / 2 * (y.2 - d.φc) ^ 2 -
      v0' * (y.1 - d.θc) - v1 / 2 * (y.1 - d.θc) ^ 2) (u1 * (y.1 - d.θc) * (y.2 - d.φc))
    have ht2 := abs_sub (u0' * (y.2 - d.φc) + u2 / 2 * (y.2 - d.φc) ^ 2 -
      v0' * (y.1 - d.θc)) (v1 / 2 * (y.1 - d.θc) ^ 2)
    have ht3 := abs_sub (u0' * (y.2 - d.φc) + u2 / 2 * (y.2 - d.φc) ^ 2) (v0' * (y.1 - d.θc))
    have ht4 := abs_add_le (u0' * (y.2 - d.φc)) (u2 / 2 * (y.2 - d.φc) ^ 2)
    have ha1 : |u0' * (y.2 - d.φc)| ≤ (|u0| + (|u1| + |u2|) * C0) * C0 * |ε| := by
      rw [abs_mul]; exact (mul_le_mul hu0' hy2' (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ha2 : |u2 / 2 * (y.2 - d.φc) ^ 2| ≤ (|u2| / 2) * C0 ^ 2 * |ε| := by
      rw [abs_mul, abs_div, abs_two, abs_pow]
      have hc : 0 ≤ |u2| / 2 := div_nonneg (abs_nonneg u2) two_pos.le
      have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy2' 2) hc
      exact (h1.trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hε_sq (mul_nonneg hc (sq_nonneg C0)))
    have ha3 : |v0' * (y.1 - d.θc)| ≤ (|v0| + (|v1| + |u1|) * C0) * C0 * |ε| := by
      rw [abs_mul]; exact (mul_le_mul hv0' hy1' (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ha4 : |v1 / 2 * (y.1 - d.θc) ^ 2| ≤ (|v1| / 2) * C0 ^ 2 * |ε| := by
      rw [abs_mul, abs_div, abs_two, abs_pow]
      have hc : 0 ≤ |v1| / 2 := div_nonneg (abs_nonneg v1) two_pos.le
      have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy1' 2) hc
      exact (h1.trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hε_sq (mul_nonneg hc (sq_nonneg C0)))
    have ha5 : |u1 * (y.1 - d.θc) * (y.2 - d.φc)| ≤ |u1| * C0 ^ 2 * |ε| := by
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hy1' (abs_nonneg u1)) hy2'
        (abs_nonneg _) (mul_nonneg (abs_nonneg u1) (mul_nonneg hC0.le (abs_nonneg ε)))
      exact (h1.trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hε_sq (mul_nonneg (abs_nonneg u1) (sq_nonneg C0)))
    dsimp only [Mpoly]; linarith
  refine ⟨hKΔ, ?_⟩
  rw [abs_mul, abs_mul, abs_neg]
  calc |KΔ| * |ε| * |_| ≤ (KΔ0 * |ε|) * |ε| * (Mpoly * |ε|) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hKΔ (abs_nonneg _)) hpoly (abs_nonneg _)
          (by positivity)
    _ = (KΔ0 * Mpoly) * |ε| ^ 3 := by ring

private lemma awb2_deriv_errs (P : SphericalParams)
    (d : CartesianCell2D) (hi H0 u0 u1 u2 v0 v1 θi φi ε u0' v0' KΔ KΔ0 Mv Cη Msl : ℝ)
    (hKΔ0 : 0 ≤ KΔ0) (hMv : 0 ≤ Mv) (hCη : 0 ≤ Cη) (hε1 : |ε| ≤ 1)
    (hu0' : u0' = u0 + u1 * (d.θc - θi) + u2 * (d.φc - φi))
    (hv0' : v0' = v0 + v1 * (d.θc - θi) - u1 * (d.φc - φi))
    (hKΔ : |KΔ| ≤ KΔ0 * |ε|)
    (pT Δη : ℝ × ℝ → ℝ) (flη : Fin 5 → ℝ)
    (hΔη_def : ∀ y : ℝ × ℝ, Δη y = -KΔ * ε *
      (u0' * (y.2 - d.φc) + (u2 / 2) * (y.2 - d.φc) ^ 2 -
       v0' * (y.1 - d.θc) - (v1 / 2) * (y.1 - d.θc) ^ 2 +
       u1 * (y.1 - d.θc) * (y.2 - d.φc)))
    (hpT_fun : ∀ y : ℝ × ℝ, pT y = awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 θi φi y +
      Δη y * sigmaCoord y.2 + musclRecon2D d.θc d.φc d.dθ d.dφ y flη)
    (x : ℝ × ℝ) (hΔx : |Δη x| ≤ Cη * |ε| ^ 3)
    (hb1 : |awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2| ≤ Mv * |ε|)
    (hb2 : |awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2| ≤ Mv * |ε|)
    (hs1 : |minmodSlope d.dθ (flη 2) (flη 0) (flη 3)| ≤ Msl * |ε| ^ 2)
    (hs2 : |minmodSlope d.dφ (flη 4) (flη 0) (flη 1)| ≤ Msl * |ε| ^ 2) :
    let ησ0 := awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 θi φi
    let Cgrad := KΔ0 * Mv + Cη + Msl
    |deriv (fun θ' ↦ pT (θ', x.2)) x.1 - deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ Cgrad * |ε| ^ 2 ∧
    |deriv (fun φ' ↦ pT (x.1, φ')) x.2 - deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ Cgrad * |ε| ^ 2 := by
  let ησ0 := awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 θi φi
  let Cgrad := KΔ0 * Mv + Cη + Msl
  have hσ_abs : |sigmaCoord x.2| ≤ 1 := by rw [sigmaCoord_def]; exact Real.abs_cos_le_one _
  have hdθ_err : |deriv (fun θ' ↦ pT (θ', x.2)) x.1 -
      deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ Cgrad * |ε| ^ 2 := by
    have hf1 : DifferentiableAt ℝ (fun θ' ↦ ησ0 (θ', x.2)) x.1 := by
      have heq : (fun θ' ↦ ησ0 (θ', x.2)) =
          fun θ' ↦ (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' x.2 - H0) * sigmaCoord x.2 := by
        ext θ'; dsimp only [ησ0]; rw [awbEtaSigma2_def]
      rw [heq]
      exact ((awbHeight2_differentiableAt_theta P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2).sub_const
        H0).mul_const _
    have hΔθ : HasDerivAt (fun θ' ↦ Δη (θ', x.2))
        (KΔ * awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2) x.1 := by
      have hs : HasDerivAt (fun θ' ↦ θ' - d.θc) 1 x.1 := (hasDerivAt_id' x.1).sub_const d.θc
      have hsub : HasDerivAt (fun θ' ↦ u0' * (x.2 - d.φc) + (u2 / 2) * (x.2 - d.φc) ^ 2 -
            v0' * (θ' - d.θc) - (v1 / 2) * (θ' - d.θc) ^ 2 + u1 * (θ' - d.θc) * (x.2 - d.φc))
          (0 - v0' * 1 - (v1 / 2) * (↑2 * (x.1 - d.θc) ^ (2 - 1) * 1) +
            u1 * 1 * (x.2 - d.φc)) x.1 :=
        (((hasDerivAt_const x.1 _).sub (hs.const_mul v0')).sub
          ((hs.pow 2).const_mul (v1 / 2))).add ((hs.const_mul u1).mul_const (x.2 - d.φc))
      refine ((hsub.const_mul (-KΔ * ε)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ' ↦ by
          dsimp only; rw [hΔη_def (θ', x.2)])).congr_deriv ?_
      rw [awbSigmaVelPhi2_def, localSigmaVelPhi2_def, hv0']; ring
    have hmθ : HasDerivAt (fun θ' ↦ musclRecon2D d.θc d.φc d.dθ d.dφ (θ', x.2) flη)
        (minmodSlope d.dθ (flη 2) (flη 0) (flη 3)) x.1 := by
      have heq : (fun θ' ↦ musclRecon2D d.θc d.φc d.dθ d.dφ (θ', x.2) flη) = fun θ' ↦
          flη 0 + minmodSlope d.dθ (flη 2) (flη 0) (flη 3) * (θ' - d.θc) +
            minmodSlope d.dφ (flη 4) (flη 0) (flη 1) * (x.2 - d.φc) := by
        ext θ'; rw [musclRecon2D_def]
      rw [heq]
      exact (((((hasDerivAt_id' x.1).sub_const d.θc).const_mul _).const_add _).add_const _
        ).congr_deriv (by ring)
    have hrem : HasDerivAt (fun θ' ↦ Δη (θ', x.2) * sigmaCoord x.2 +
          musclRecon2D d.θc d.φc d.dθ d.dφ (θ', x.2) flη)
        (KΔ * awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2 * sigmaCoord x.2 +
          minmodSlope d.dθ (flη 2) (flη 0) (flη 3)) x.1 := (hΔθ.mul_const _).add hmθ
    have hadd : deriv (fun θ' ↦ pT (θ', x.2)) x.1 = deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1 +
        (KΔ * awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2 * sigmaCoord x.2 +
          minmodSlope d.dθ (flη 2) (flη 0) (flη 3)) :=
      ((hf1.hasDerivAt.add hrem).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ' ↦ by
          dsimp only [ησ0, Pi.add_apply]; rw [hpT_fun]; ring)).deriv
    rw [hadd, add_sub_cancel_left]
    calc |KΔ * awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2 * sigmaCoord x.2 +
          minmodSlope d.dθ (flη 2) (flη 0) (flη 3)|
        ≤ |KΔ| * |awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2| * |sigmaCoord x.2| +
            |minmodSlope d.dθ (flη 2) (flη 0) (flη 3)| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ (KΔ0 * |ε|) * (Mv * |ε|) * 1 + Msl * |ε| ^ 2 := by gcongr
      _ = (KΔ0 * Mv + Msl) * |ε| ^ 2 := by ring
      _ ≤ Cgrad * |ε| ^ 2 :=
          mul_le_mul_of_nonneg_right (by dsimp only [Cgrad]; linarith) (sq_nonneg _)
  have hdφ_err : |deriv (fun φ' ↦ pT (x.1, φ')) x.2 -
      deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ Cgrad * |ε| ^ 2 := by
    have hcos : HasDerivAt sigmaCoord (-Real.sin x.2) x.2 := by
      rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos x.2
    have hf1 : DifferentiableAt ℝ (fun φ' ↦ ησ0 (x.1, φ')) x.2 := by
      have heq : (fun φ' ↦ ησ0 (x.1, φ')) =
          fun φ' ↦ (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 φ' - H0) * sigmaCoord φ' := by
        ext φ'; dsimp only [ησ0]; rw [awbEtaSigma2_def]
      rw [heq]
      exact ((awbHeight2_differentiableAt_phi P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2).sub_const
        H0).mul hcos.differentiableAt
    have hΔφ : HasDerivAt (fun φ' ↦ Δη (x.1, φ'))
        (-KΔ * awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2) x.2 := by
      have hs : HasDerivAt (fun φ' ↦ φ' - d.φc) 1 x.2 := (hasDerivAt_id' x.2).sub_const d.φc
      have hsub : HasDerivAt (fun φ' ↦ u0' * (φ' - d.φc) + (u2 / 2) * (φ' - d.φc) ^ 2 -
            v0' * (x.1 - d.θc) - (v1 / 2) * (x.1 - d.θc) ^ 2 + u1 * (x.1 - d.θc) * (φ' - d.φc))
          (u0' * 1 + (u2 / 2) * (↑2 * (x.2 - d.φc) ^ (2 - 1) * 1) - 0 - 0 +
            u1 * (x.1 - d.θc) * 1) x.2 := by
        have h1 := (((hs.const_mul u0').add ((hs.pow 2).const_mul (u2 / 2))).sub_const
          (v0' * (x.1 - d.θc))).sub_const ((v1 / 2) * (x.1 - d.θc) ^ 2)
        exact ((h1.add (hs.const_mul (u1 * (x.1 - d.θc)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun φ' ↦ by
            dsimp only [Pi.add_apply, Pi.pow_apply])).congr_deriv (by ring)
      refine ((hsub.const_mul (-KΔ * ε)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun φ' ↦ by
          dsimp only; rw [hΔη_def (x.1, φ')])).congr_deriv ?_
      rw [awbVelTheta2_def, localVelTheta2_def, hu0']; ring
    have hmφ : HasDerivAt (fun φ' ↦ musclRecon2D d.θc d.φc d.dθ d.dφ (x.1, φ') flη)
        (minmodSlope d.dφ (flη 4) (flη 0) (flη 1)) x.2 := by
      have heq : (fun φ' ↦ musclRecon2D d.θc d.φc d.dθ d.dφ (x.1, φ') flη) = fun φ' ↦
          flη 0 + minmodSlope d.dθ (flη 2) (flη 0) (flη 3) * (x.1 - d.θc) +
            minmodSlope d.dφ (flη 4) (flη 0) (flη 1) * (φ' - d.φc) := by
        ext φ'; rw [musclRecon2D_def]
      rw [heq]
      exact ((((hasDerivAt_id' x.2).sub_const d.φc).const_mul _).const_add _).congr_deriv (by ring)
    have hrem : HasDerivAt (fun φ' ↦ Δη (x.1, φ') * sigmaCoord φ' +
          musclRecon2D d.θc d.φc d.dθ d.dφ (x.1, φ') flη)
        ((-KΔ * awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2) * sigmaCoord x.2 +
          Δη x * (-Real.sin x.2) + minmodSlope d.dφ (flη 4) (flη 0) (flη 1)) x.2 :=
      ((hΔφ.mul hcos).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).add hmφ
    have hadd : deriv (fun φ' ↦ pT (x.1, φ')) x.2 = deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2 +
        ((-KΔ * awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2) * sigmaCoord x.2 +
          Δη x * (-Real.sin x.2) + minmodSlope d.dφ (flη 4) (flη 0) (flη 1)) :=
      ((hf1.hasDerivAt.add hrem).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun φ' ↦ by
          dsimp only [ησ0, Pi.add_apply]; rw [hpT_fun]; ring)).deriv
    rw [hadd, add_sub_cancel_left]
    have hsin_abs : |-Real.sin x.2| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one _
    have hε3_le2 : |ε| ^ 3 ≤ |ε| ^ 2 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
      exact (mul_le_mul_of_nonneg_left hε1 (sq_nonneg _)).trans_eq (mul_one _)
    calc |(-KΔ * awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2) * sigmaCoord x.2 +
          Δη x * (-Real.sin x.2) + minmodSlope d.dφ (flη 4) (flη 0) (flη 1)|
        ≤ |KΔ| * |awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2| * |sigmaCoord x.2| +
            |Δη x| * |-Real.sin x.2| + |minmodSlope d.dφ (flη 4) (flη 0) (flη 1)| := by
          have ht := (abs_add_le ((-KΔ * awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2) * sigmaCoord x.2 +
            Δη x * (-Real.sin x.2)) (minmodSlope d.dφ (flη 4) (flη 0) (flη 1))).trans
            (add_le_add (abs_add_le _ _) le_rfl)
          rw [abs_mul, abs_mul, abs_mul, abs_neg KΔ] at ht; exact ht
      _ ≤ (KΔ0 * |ε|) * (Mv * |ε|) * 1 + (Cη * |ε| ^ 3) * 1 + Msl * |ε| ^ 2 := by gcongr
      _ ≤ (KΔ0 * |ε|) * (Mv * |ε|) * 1 + (Cη * |ε| ^ 2) * 1 + Msl * |ε| ^ 2 := by gcongr
      _ = Cgrad * |ε| ^ 2 := by dsimp only [Cgrad]; ring
  exact ⟨hdθ_err, hdφ_err⟩

private lemma awb2_pt_vals (H0 h0 σ uθ σuφ ησ0 Δη r21 r221 r2221 r22221
    mη mθ mφ Mv Cη Bfl Cmuscl e : ℝ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hMv : 0 ≤ Mv) (hCη : 0 ≤ Cη) (hBfl : Bfl = Cη * (1 + Mv)) (hCm : 0 ≤ Cmuscl)
    (hu : |uθ| ≤ Mv * e) (hv : |σuφ| ≤ Mv * e)
    (hησ0 : ησ0 = (h0 - H0) * σ)
    (hr21 : r21 = ησ0 + Δη * σ + mη)
    (hr221 : r221 = h0 * σ * uθ + Δη * σ * uθ + mθ)
    (hr2221 : r2221 = h0 * σuφ + Δη * σuφ + mφ)
    (hr22221 : r22221 = r21) (hΔ : |Δη| ≤ Cη * e ^ 3)
    (hmη : |mη| ≤ Cmuscl * e ^ 3) (hmθ : |mθ| ≤ Cmuscl * e ^ 3)
    (hmφ : |mφ| ≤ Cmuscl * e ^ 3) :
    let w0 : Fin 3 → ℝ := ![h0 * σ, h0 * σ * uθ, h0 * σuφ]
    let wR : Fin 3 → ℝ := ![r21 + H0 * σ, r221, r2221]
    |r22221 - ησ0| ≤ (Bfl + Cmuscl) * e ^ 3 ∧
      ‖wR - w0‖ ≤ (Bfl + Cmuscl) * e ^ 3 := by
  have hσ_abs : |σ| ≤ 1 := by rw [abs_of_nonneg hσ0]; exact hσ1
  have hu1 : |uθ| ≤ Mv := hu.trans ((mul_le_mul_of_nonneg_left he1 hMv).trans_eq (mul_one _))
  have hv1 : |σuφ| ≤ Mv := hv.trans ((mul_le_mul_of_nonneg_left he1 hMv).trans_eq (mul_one _))
  have hCη_le : Cη ≤ Bfl := by rw [hBfl]; exact le_mul_of_one_le_right hCη (by linarith)
  have hCηMv : Cη * Mv ≤ Bfl := by rw [hBfl]; exact mul_le_mul_of_nonneg_left (by linarith) hCη
  have hBfl0 : 0 ≤ Bfl := le_trans hCη hCη_le
  have hCval0 : 0 ≤ Bfl + Cmuscl := add_nonneg hBfl0 hCm
  have hpT : |r22221 - ησ0| ≤ (Bfl + Cmuscl) * e ^ 3 := by
    rw [show r22221 - ησ0 = Δη * σ + mη by rw [hr22221, hr21]; ring]
    have h1 : |Δη * σ + mη| ≤ |Δη| * |σ| + |mη| :=
      (abs_add_le _ _).trans (by rw [abs_mul])
    have h2 : |Δη| * |σ| ≤ (Cη * e ^ 3) * 1 :=
      mul_le_mul hΔ hσ_abs (abs_nonneg _) (mul_nonneg hCη (pow_nonneg he0 3))
    nlinarith [pow_nonneg he0 3]
  have hw0 : |(r21 + H0 * σ) - h0 * σ| ≤ (Bfl + Cmuscl) * e ^ 3 := by
    rwa [show (r21 + H0 * σ) - h0 * σ = r22221 - ησ0 by rw [hr22221, hησ0]; ring]
  have hw1 : |r221 - h0 * σ * uθ| ≤ (Bfl + Cmuscl) * e ^ 3 := by
    rw [show r221 - h0 * σ * uθ = Δη * σ * uθ + mθ by rw [hr221]; ring]
    have h1 : |Δη * σ * uθ + mθ| ≤ |Δη| * |σ| * |uθ| + |mθ| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have h2 : |Δη| * |σ| * |uθ| ≤ (Cη * e ^ 3) * 1 * Mv :=
      mul_le_mul (mul_le_mul hΔ hσ_abs (abs_nonneg _) (mul_nonneg hCη (pow_nonneg he0 3)))
        hu1 (abs_nonneg _) (mul_nonneg (mul_nonneg hCη (pow_nonneg he0 3)) zero_le_one)
    nlinarith [pow_nonneg he0 3]
  have hw2 : |r2221 - h0 * σuφ| ≤ (Bfl + Cmuscl) * e ^ 3 := by
    rw [show r2221 - h0 * σuφ = Δη * σuφ + mφ by rw [hr2221]; ring]
    have h1 : |Δη * σuφ + mφ| ≤ |Δη| * |σuφ| + |mφ| :=
      (abs_add_le _ _).trans (by rw [abs_mul])
    have h2 : |Δη| * |σuφ| ≤ (Cη * e ^ 3) * Mv :=
      mul_le_mul hΔ hv1 (abs_nonneg _) (mul_nonneg hCη (pow_nonneg he0 3))
    nlinarith [pow_nonneg he0 3]
  refine ⟨hpT, ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCval0 (pow_nonneg he0 3))]
  intro j; rw [Pi.sub_apply, Real.norm_eq_abs]; fin_cases j
  exacts [hw0, hw1, hw2]

/-! ### 1. Uniform Single-Cell Accuracy for `musclAwb2WbRec` -/

/-- Uniform single-cell $\mathcal{O}(|\epsilon|^3)$ value and $\mathcal{O}(|\epsilon|^2)$ gradient
accuracy for `musclAwb2WbRec` over cells `d` in the 4-neighbor neighborhood of `meshCoupledCell`.
Because `midpointCellRule` evaluates pointwise at stencil cell centers, `localCoeffs2` recovers the
shifted affine velocity coefficients identically and only the frozen Coriolis latitude difference
$f(d.\varphi_c) - f(\varphi_i) = \mathcal{O}(|\epsilon|)$ introduces an $\mathcal{O}(|\epsilon|^3)$
free-surface discrepancy and $\mathcal{O}(|\epsilon|^2)$ MUSCL-limited fluctuation slopes. -/
theorem musclAwb2_cell_approx (P : SphericalParams)
    (θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi) (u0 u1 u2 v0 v1 : ℝ) :
    let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ
    let w0 : ℝ → ℝ × ℝ → Fin 3 → ℝ := fun ε ↦ awbState2 P hi ε u0 u1 u2 v0 v1 θi φi
    let ησ0 : ℝ → ℝ × ℝ → ℝ := fun ε ↦ awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 θi φi
    let wbRec : ℝ → CartesianCell2D →
        (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) ×
          (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) := fun ε d ↦
      musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 d ε
    ∃ δ Cval Cgrad Cmom : ℝ, 0 < δ ∧ 0 ≤ Cval ∧ 0 ≤ Cgrad ∧ 0 ≤ Cmom ∧
      ∀ (ε : ℝ), ε ≠ 0 → |ε| ≤ δ →
        ∀ (d : CartesianCell2D),
          d.dθ = (cm ε).dθ → d.dφ = (cm ε).dφ →
          |d.θc - θi| ≤ (cm ε).dθ → |d.φc - φi| ≤ (cm ε).dφ →
          (wbRec ε d).1 (d.θc, d.φc) = w0 ε (d.θc, d.φc) 0 ∧
          ∀ x : ℝ × ℝ, |x.1 - d.θc| ≤ d.dθ → |x.2 - d.φc| ≤ d.dφ →
            let wR : Fin 3 → ℝ :=
              ![(wbRec ε d).2.1 x + H0 * sigmaCoord x.2,
                (wbRec ε d).2.2.1 x, (wbRec ε d).2.2.2.1 x]
            let pT : ℝ × ℝ → ℝ := (wbRec ε d).2.2.2.2.1
            sigmaCoord φi / 2 ≤ sigmaCoord x.2 ∧ sigmaCoord x.2 ≤ 1 ∧
            (hi / 2) * (sigmaCoord φi / 2) ≤ w0 ε x 0 ∧
            |w0 ε x 1| ≤ Cmom * |ε| ∧ |w0 ε x 2| ≤ Cmom * |ε| ∧
            ‖wR - w0 ε x‖ ≤ Cval * |ε| ^ 3 ∧
            |pT x - ησ0 ε x| ≤ Cval * |ε| ^ 3 ∧
            |deriv (fun θ' ↦ pT (θ', x.2)) x.1 -
              deriv (fun θ' ↦ ησ0 ε (θ', x.2)) x.1| ≤ Cgrad * |ε| ^ 2 ∧
            |deriv (fun φ' ↦ pT (x.1, φ')) x.2 -
              deriv (fun φ' ↦ ησ0 ε (x.1, φ')) x.2| ≤ Cgrad * |ε| ^ 2 := by
  intro cm w0 ησ0 wbRec
  let C0 := max cθ cφ
  let cLo := min cθ cφ
  have hC0 : 0 < C0 := hcθ.trans_le (le_max_left _ _)
  have hcLo : 0 < cLo := lt_min hcθ hcφ
  let Mv : ℝ := |u0| + |v0| + (2 * |u1| + |u2| + |v1|) * (2 * C0)
  have hMv : 0 ≤ Mv := by positivity
  let Mη : ℝ := (P.R * (2 * |P.Ω|) / P.g) *
    (|u0| * (2 * C0) + (|u2| / 2) * (2 * C0) ^ 2 + |v0| * (2 * C0) +
      (|v1| / 2) * (2 * C0) ^ 2 + |u1| * (2 * C0) * (2 * C0))
  have hMη : 0 ≤ Mη := by have := P.hR; have := P.hg; positivity
  let Cmom : ℝ := ((3 / 2 : ℝ) * hi) * Mv
  let KΔ0 : ℝ := (P.R * (2 * |P.Ω|) / P.g) * C0
  let Mpoly : ℝ := (|u0| + (|u1| + |u2|) * C0) * C0 + (|u2| / 2) * C0 ^ 2 +
    (|v0| + (|v1| + |u1|) * C0) * C0 + (|v1| / 2) * C0 ^ 2 + |u1| * C0 ^ 2
  let Cη : ℝ := KΔ0 * Mpoly
  let Bfl : ℝ := Cη * (1 + Mv)
  let Msl : ℝ := 2 * Bfl / cLo
  let Cmuscl : ℝ := Bfl + 2 * Msl * C0
  let Cval : ℝ := Bfl + Cmuscl
  let Cgrad : ℝ := KΔ0 * Mv + Cη + Msl
  have hKΔ0 : 0 ≤ KΔ0 := by have := P.hR; have := P.hg; positivity
  have hMpoly : 0 ≤ Mpoly := by positivity
  have hCη : 0 ≤ Cη := mul_nonneg hKΔ0 hMpoly
  have hBfl : 0 ≤ Bfl := mul_nonneg hCη (by linarith)
  have hMsl : 0 ≤ Msl := by positivity
  have hCmuscl : 0 ≤ Cmuscl := by positivity
  have hCval : 0 ≤ Cval := by positivity
  have hCgrad : 0 ≤ Cgrad := by positivity
  have hCmom : 0 ≤ Cmom := mul_nonneg (by linarith) hMv
  let δ : ℝ := min 1 (min (sigmaCoord φi / (4 * C0)) (hi / (2 * (Mη + 1))))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨δ, Cval, Cgrad, Cmom, hδ, hCval, hCgrad, hCmom, ?_⟩
  intro ε hε0 hεδ d hdθ hdφ hd_cθ hd_cφ
  have hε1 : |ε| ≤ 1 := hεδ.trans (min_le_left _ _)
  have hεσ : |ε| ≤ sigmaCoord φi / (4 * C0) :=
    (hεδ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεη : |ε| ≤ hi / (2 * (Mη + 1)) :=
    (hεδ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr_pos : 0 < |ε| := abs_pos.mpr hε0
  have hdθ_pos : 0 < d.dθ := d.hdθ
  have hdφ_pos : 0 < d.dφ := d.hdφ
  have hdθ_eq : d.dθ = cθ * |ε| := hdθ.trans (meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0)
  have hdφ_eq : d.dφ = cφ * |ε| := hdφ.trans (meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0)
  have hdθ_le_C0 : d.dθ ≤ C0 * |ε| := by
    rw [hdθ_eq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have hdφ_le_C0 : d.dφ ≤ C0 * |ε| := by
    rw [hdφ_eq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  have hdθ_ge_cLo : cLo * |ε| ≤ d.dθ := by
    rw [hdθ_eq]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
  have hdφ_ge_cLo : cLo * |ε| ≤ d.dφ := by
    rw [hdφ_eq]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
  have hbox_pt : ∀ y : ℝ × ℝ, |y.1 - d.θc| ≤ d.dθ → |y.2 - d.φc| ≤ d.dφ →
      sigmaCoord φi / 2 ≤ sigmaCoord y.2 ∧ sigmaCoord y.2 ≤ 1 ∧
      |awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 - hi| ≤ hi / 2 ∧
      hi / 2 ≤ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 ∧
      awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 ≤ (3 / 2) * hi ∧
      |awbVelTheta2 ε u0 u1 u2 θi φi y.1 y.2| ≤ Mv * |ε| ∧
      |awbSigmaVelPhi2 ε v0 v1 u1 θi φi y.1 y.2| ≤ Mv * |ε| := fun y hy1 hy2 ↦
    awb2_pt_box P θi φi cθ cφ hi hcθ hcφ u0 u1 u2 v0 v1 ε hε0 hε1 hεσ hεη d
      hdθ hdφ hd_cθ hd_cφ y hy1 hy2
  have hst_pt : ∀ k : Fin 5,
      |((stencil5 d k).θc - d.θc)| ≤ d.dθ ∧ |((stencil5 d k).φc - d.φc)| ≤ d.dφ := fun k ↦ by
    fin_cases k <;> simp [abs_of_pos, hdθ_pos, hdφ_pos, hdθ_pos.le, hdφ_pos.le]
  let avg5 : Fin 5 → (ℝ × ℝ → ℝ) → ℝ := fun k f ↦ midpointCellRule.applyOn (stencil5 d k) f
  let hσBar : Fin 5 → ℝ := fun k ↦ avg5 k (fun x ↦ w0 ε x 0)
  let ησBar : Fin 5 → ℝ := fun k ↦ hσBar k - avg5 k (fun x ↦ H0 * sigmaCoord x.2)
  let QθBar : Fin 5 → ℝ := fun k ↦ avg5 k (fun x ↦ w0 ε x 1)
  let QφBar : Fin 5 → ℝ := fun k ↦ avg5 k (fun x ↦ w0 ε x 2)
  let uθBar : Fin 5 → ℝ := fun k ↦ QθBar k / hσBar k
  let σuφBar : Fin 5 → ℝ := fun k ↦ avg5 k (fun x ↦ sigmaCoord x.2) * (QφBar k / hσBar k)
  let coeffs := localCoeffs2 d.dθ d.dφ uθBar σuφBar
  let CStar := localC2 (ησBar 0) d.φc
  let ηRecStar : ℝ × ℝ → ℝ := fun x ↦
    localEta2 P CStar coeffs.1 coeffs.2.1 coeffs.2.2.1 coeffs.2.2.2.1 coeffs.2.2.2.2
      d.θc d.φc x.1 x.2
  let ησRecStar : ℝ × ℝ → ℝ := fun x ↦ ηRecStar x * sigmaCoord x.2
  let QθRecStar : ℝ × ℝ → ℝ := fun x ↦ ((ηRecStar x + H0) * sigmaCoord x.2) *
    localVelTheta2 coeffs.1 coeffs.2.1 coeffs.2.2.1 d.θc d.φc x.1 x.2
  let QφRecStar : ℝ × ℝ → ℝ := fun x ↦ (ηRecStar x + H0) *
    localSigmaVelPhi2 coeffs.2.2.2.1 coeffs.2.2.2.2 coeffs.2.1 d.θc d.φc x.1 x.2
  let ησStarBar : Fin 5 → ℝ := fun k ↦ avg5 k ησRecStar
  let QθStarBar : Fin 5 → ℝ := fun k ↦ avg5 k QθRecStar
  let QφStarBar : Fin 5 → ℝ := fun k ↦ avg5 k QφRecStar
  have hwb_def : wbRec ε d = wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ)
      ησRecStar QθRecStar QφRecStar hσBar ησBar QθBar QφBar 0
      ησStarBar QθStarBar QφStarBar := rfl
  have hcenter_eq : (wbRec ε d).1 (d.θc, d.φc) = w0 ε (d.θc, d.φc) 0 := by
    rw [hwb_def, wbReconstruct_def]; dsimp only
    rw [musclRecon2D_def]
    simp only [sub_self, mul_zero, add_zero, hσBar, avg5, stencil5_zero,
      midpointCellRule_applyOn_eq']
  refine ⟨hcenter_eq, ?_⟩
  have hu_pt (k : Fin 5) :
      uθBar k = awbVelTheta2 ε u0 u1 u2 θi φi (stencil5 d k).θc (stencil5 d k).φc := by
    have hb := hbox_pt ((stencil5 d k).θc, (stencil5 d k).φc) (hst_pt k).1 (hst_pt k).2
    have hh0 : awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi
        (stencil5 d k).θc (stencil5 d k).φc ≠ 0 := by linarith [hb.2.2.2.1]
    have hσ0 : sigmaCoord (stencil5 d k).φc ≠ 0 := by linarith [hb.1]
    dsimp only [uθBar, QθBar, hσBar, avg5, w0]
    rw [midpointCellRule_applyOn_eq', midpointCellRule_applyOn_eq', awbState2_one, awbState2_zero]
    field_simp
  have hv_pt (k : Fin 5) :
      σuφBar k = awbSigmaVelPhi2 ε v0 v1 u1 θi φi (stencil5 d k).θc (stencil5 d k).φc := by
    have hb := hbox_pt ((stencil5 d k).θc, (stencil5 d k).φc) (hst_pt k).1 (hst_pt k).2
    have hh0 : awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi
        (stencil5 d k).θc (stencil5 d k).φc ≠ 0 := by linarith [hb.2.2.2.1]
    have hσ0 : sigmaCoord (stencil5 d k).φc ≠ 0 := by linarith [hb.1]
    dsimp only [σuφBar, QφBar, hσBar, avg5, w0]
    rw [midpointCellRule_applyOn_eq', midpointCellRule_applyOn_eq', midpointCellRule_applyOn_eq',
      awbState2_two, awbState2_zero]
    field_simp
  set u0' := u0 + u1 * (d.θc - θi) + u2 * (d.φc - φi)
  set v0' := v0 + v1 * (d.θc - θi) - u1 * (d.φc - φi)
  have hu_sh : ∀ θ φ, awbVelTheta2 ε u0 u1 u2 θi φi θ φ =
      awbVelTheta2 ε u0' u1 u2 d.θc d.φc θ φ := fun θ φ ↦ by
    dsimp only [u0']
    rw [awbVelTheta2_def, awbVelTheta2_def, localVelTheta2_def, localVelTheta2_def]; ring
  have hv_sh : ∀ θ φ, awbSigmaVelPhi2 ε v0 v1 u1 θi φi θ φ =
      awbSigmaVelPhi2 ε v0' v1 u1 d.θc d.φc θ φ := fun θ φ ↦ by
    dsimp only [v0']
    rw [awbSigmaVelPhi2_def, awbSigmaVelPhi2_def, localSigmaVelPhi2_def, localSigmaVelPhi2_def]
    ring
  have hcoeffs : coeffs = (ε * u0', ε * u1, ε * u2, ε * v0', ε * v1) := by
    have hdθ0 : d.dθ ≠ 0 := hdθ_pos.ne'; have hdφ0 : d.dφ ≠ 0 := hdφ_pos.ne'
    have hden : 2 * (d.dθ ^ 2 + d.dφ ^ 2) ≠ 0 := by positivity
    dsimp only [coeffs]
    rw [localCoeffs2_def, hu_pt 0, hu_pt 1, hu_pt 2, hu_pt 3, hu_pt 4,
      hv_pt 0, hv_pt 1, hv_pt 2, hv_pt 3, hv_pt 4]
    simp only [hu_sh, hv_sh, stencil5_zero, stencil5_one, stencil5_two, stencil5_three,
      stencil5_four, neighborCell_north, neighborCell_west, neighborCell_east, neighborCell_south,
      awbVelTheta2_def, localVelTheta2_def, awbSigmaVelPhi2_def, localSigmaVelPhi2_def]
    refine Prod.ext (by ring) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (by ring) ?_))) <;>
      (field_simp; ring)
  have hC : CStar = awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi d.θc d.φc - H0 := by
    have hb0 := hbox_pt (d.θc, d.φc) (by simp [hdθ_pos.le]) (by simp [hdφ_pos.le])
    have hσ0 : sigmaCoord d.φc ≠ 0 := by linarith [hb0.1]
    dsimp only [CStar, ησBar, hσBar, avg5, w0]
    rw [localC2_def, midpointCellRule_applyOn_eq', midpointCellRule_applyOn_eq', stencil5_zero,
      awbState2_zero]
    field_simp
  set Δf : ℝ := coriolisParam P.Ω d.φc - coriolisParam P.Ω φi
  set KΔ : ℝ := (P.R / P.g) * Δf
  let Δη : ℝ × ℝ → ℝ := fun x ↦
    -KΔ * ε * (u0' * (x.2 - d.φc) + (u2 / 2) * (x.2 - d.φc) ^ 2 -
      v0' * (x.1 - d.θc) - (v1 / 2) * (x.1 - d.θc) ^ 2 + u1 * (x.1 - d.θc) * (x.2 - d.φc))
  have hΔη_eq : ∀ x : ℝ × ℝ,
      ηRecStar x = (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 - H0) + Δη x := fun x ↦ by
    dsimp only [ηRecStar, Δη, KΔ, Δf]
    rw [hC, hcoeffs, awbHeight2_def, awbHeight2_def, localEta2_def, localEta2_def, localEta2_def]
    dsimp only [u0', v0']; ring
  have hQθ_eq : ∀ x : ℝ × ℝ,
      QθRecStar x = w0 ε x 1 + Δη x * sigmaCoord x.2 * awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2 :=
    fun x ↦ by
      dsimp only [QθRecStar, w0]
      rw [hΔη_eq x, hcoeffs, awbState2_one, hu_sh, awbVelTheta2_eq_localVelTheta2]; ring
  have hQφ_eq : ∀ x : ℝ × ℝ,
      QφRecStar x = w0 ε x 2 + Δη x * awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2 := fun x ↦ by
    dsimp only [QφRecStar, w0]
    rw [hΔη_eq x, hcoeffs, awbState2_two, hv_sh, awbSigmaVelPhi2_eq_localSigmaVelPhi2]; ring
  have hησ_eq : ∀ x : ℝ × ℝ,
      ησRecStar x = ησ0 ε x + Δη x * sigmaCoord x.2 := fun x ↦ by
    dsimp only [ησRecStar, ησ0]; rw [hΔη_eq x, awbEtaSigma2_def]; ring
  have hKΔ : |KΔ| ≤ KΔ0 * |ε| :=
    (awb2_delta_eta_bound P θi φi cθ cφ u0 u1 u2 v0 v1 hcθ hcφ ε hε0 hε1 d
      hdθ hdφ hd_cθ hd_cφ (d.θc, d.φc) (by simp [hdθ_pos.le]) (by simp [hdφ_pos.le])).1
  have hΔη_b : ∀ y : ℝ × ℝ, |y.1 - d.θc| ≤ d.dθ → |y.2 - d.φc| ≤ d.dφ →
      |Δη y| ≤ Cη * |ε| ^ 3 := fun y hy1 hy2 ↦
    (awb2_delta_eta_bound P θi φi cθ cφ u0 u1 u2 v0 v1 hcθ hcφ ε hε0 hε1 d
      hdθ hdφ hd_cθ hd_cφ y hy1 hy2).2
  let flη : Fin 5 → ℝ := fun k ↦ ησBar k - ησStarBar k
  let flθ : Fin 5 → ℝ := fun k ↦ QθBar k - QθStarBar k
  let flφ : Fin 5 → ℝ := fun k ↦ QφBar k - QφStarBar k
  have hfl_b : ∀ k : Fin 5,
      |flη k| ≤ Bfl * |ε| ^ 3 ∧ |flθ k| ≤ Bfl * |ε| ^ 3 ∧ |flφ k| ≤ Bfl * |ε| ^ 3 := fun k ↦ by
    have hst := hst_pt k
    have hΔ := hΔη_b ((stencil5 d k).θc, (stencil5 d k).φc) hst.1 hst.2
    have hb := hbox_pt ((stencil5 d k).θc, (stencil5 d k).φc) hst.1 hst.2
    have hσ_abs : |sigmaCoord (stencil5 d k).φc| ≤ 1 := by
      rw [sigmaCoord_def]; exact Real.abs_cos_le_one _
    have hu_1 : |awbVelTheta2 ε u0 u1 u2 θi φi (stencil5 d k).θc (stencil5 d k).φc| ≤ Mv :=
      hb.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hε1 hMv).trans_eq (mul_one _))
    have hv_1 : |awbSigmaVelPhi2 ε v0 v1 u1 θi φi (stencil5 d k).θc (stencil5 d k).φc| ≤ Mv :=
      hb.2.2.2.2.2.2.trans ((mul_le_mul_of_nonneg_left hε1 hMv).trans_eq (mul_one _))
    have hη_fl : flη k = -Δη ((stencil5 d k).θc, (stencil5 d k).φc) *
        sigmaCoord (stencil5 d k).φc := by
      dsimp only [flη, ησBar, hσBar, ησStarBar, avg5, w0]
      rw [midpointCellRule_applyOn_eq', midpointCellRule_applyOn_eq', midpointCellRule_applyOn_eq',
        awbState2_zero, hησ_eq]
      dsimp only [ησ0]; rw [awbEtaSigma2_def]
      ring
    have hθ_fl : flθ k = -Δη ((stencil5 d k).θc, (stencil5 d k).φc) *
        sigmaCoord (stencil5 d k).φc *
        awbVelTheta2 ε u0 u1 u2 θi φi (stencil5 d k).θc (stencil5 d k).φc := by
      dsimp only [flθ, QθBar, QθStarBar, avg5, w0]
      rw [midpointCellRule_applyOn_eq', midpointCellRule_applyOn_eq', hQθ_eq]; ring
    have hφ_fl : flφ k = -Δη ((stencil5 d k).θc, (stencil5 d k).φc) *
        awbSigmaVelPhi2 ε v0 v1 u1 θi φi (stencil5 d k).θc (stencil5 d k).φc := by
      dsimp only [flφ, QφBar, QφStarBar, avg5, w0]
      rw [midpointCellRule_applyOn_eq', midpointCellRule_applyOn_eq', hQφ_eq]; ring
    have h1Mv : (1 : ℝ) ≤ 1 + Mv := by linarith [hMv]
    have hMv1 : Mv ≤ 1 + Mv := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hη_fl, abs_mul, abs_neg]
      calc |Δη _| * |sigmaCoord _| ≤ (Cη * |ε| ^ 3) * 1 :=
            mul_le_mul hΔ hσ_abs (abs_nonneg _) (by positivity)
        _ = Cη * 1 * |ε| ^ 3 := by ring
        _ ≤ Cη * (1 + Mv) * |ε| ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1Mv hCη) (by positivity)
        _ = Bfl * |ε| ^ 3 := rfl
    · rw [hθ_fl, abs_mul, abs_mul, abs_neg]
      calc |Δη _| * |sigmaCoord _| * |awbVelTheta2 _ _ _ _ _ _ _ _|
          ≤ (Cη * |ε| ^ 3) * 1 * Mv :=
            mul_le_mul (mul_le_mul hΔ hσ_abs (abs_nonneg _) (by positivity)) hu_1
              (abs_nonneg _) (by positivity)
        _ = Cη * Mv * |ε| ^ 3 := by ring
        _ ≤ Cη * (1 + Mv) * |ε| ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMv1 hCη) (by positivity)
        _ = Bfl * |ε| ^ 3 := rfl
    · rw [hφ_fl, abs_mul, abs_neg]
      calc |Δη _| * |awbSigmaVelPhi2 _ _ _ _ _ _ _ _| ≤ (Cη * |ε| ^ 3) * Mv :=
            mul_le_mul hΔ hv_1 (abs_nonneg _) (by positivity)
        _ = Cη * Mv * |ε| ^ 3 := by ring
        _ ≤ Cη * (1 + Mv) * |ε| ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMv1 hCη) (by positivity)
        _ = Bfl * |ε| ^ 3 := rfl
  have hslope_b : ∀ (f : Fin 5 → ℝ), (∀ k, |f k| ≤ Bfl * |ε| ^ 3) →
      |minmodSlope d.dθ (f 2) (f 0) (f 3)| ≤ Msl * |ε| ^ 2 ∧
      |minmodSlope d.dφ (f 4) (f 0) (f 1)| ≤ Msl * |ε| ^ 2 := fun f hf ↦
    minmodSlope_pair_bound d.dθ d.dφ cLo Bfl |ε| hdθ_pos hdφ_pos hcLo hr_pos hBfl
      hdθ_ge_cLo hdφ_ge_cLo f hf
  have hmuscl_b : ∀ (f : Fin 5 → ℝ), (∀ k, |f k| ≤ Bfl * |ε| ^ 3) →
      ∀ x : ℝ × ℝ, |x.1 - d.θc| ≤ d.dθ → |x.2 - d.φc| ≤ d.dφ →
        |musclRecon2D d.θc d.φc d.dθ d.dφ x f| ≤ Cmuscl * |ε| ^ 3 := fun f hf x hx1 hx2 ↦
    musclRecon2D_bound_of_fl d cLo C0 Bfl |ε| hcLo hC0.le hr_pos hBfl
      hdθ_ge_cLo hdφ_ge_cLo hdθ_le_C0 hdφ_le_C0 f hf x hx1 hx2
  intro x hx1 hx2
  have hb := hbox_pt x hx1 hx2
  have hσ_pos : sigmaCoord φi / 2 ≤ sigmaCoord x.2 := hb.1
  have hσ_le1 : sigmaCoord x.2 ≤ 1 := hb.2.1
  have hw0_lo : (hi / 2) * (sigmaCoord φi / 2) ≤ w0 ε x 0 := by
    dsimp only [w0]; rw [awbState2_zero]
    exact mul_le_mul hb.2.2.2.1 hσ_pos (by positivity) (by linarith [hb.2.2.2.1])
  have hw0_1 : |w0 ε x 1| ≤ Cmom * |ε| := by
    dsimp only [w0]; rw [awbState2_one, abs_mul, abs_mul, abs_of_nonneg (by linarith [hb.2.2.2.1]),
      abs_of_nonneg (by linarith [hb.1])]
    calc _ ≤ ((3 / 2) * hi) * 1 * (Mv * |ε|) :=
          mul_le_mul (mul_le_mul hb.2.2.2.2.1 hb.2.1 (by linarith [hb.1])
              (mul_nonneg (by norm_num) hhi.le))
            hb.2.2.2.2.2.1 (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hhi.le) zero_le_one)
      _ = Cmom * |ε| := by dsimp only [Cmom]; ring
  have hw0_2 : |w0 ε x 2| ≤ Cmom * |ε| := by
    dsimp only [w0]; rw [awbState2_two, abs_mul, abs_of_nonneg (by linarith [hb.2.2.2.1])]
    calc _ ≤ ((3 / 2) * hi) * (Mv * |ε|) :=
          mul_le_mul hb.2.2.2.2.1 hb.2.2.2.2.2.2 (abs_nonneg _) (mul_nonneg (by norm_num) hhi.le)
      _ = Cmom * |ε| := by dsimp only [Cmom]; ring
  have hflη_sl := hslope_b flη fun k ↦ (hfl_b k).1
  have hflη_m := hmuscl_b flη (fun k ↦ (hfl_b k).1) x hx1 hx2
  have hflθ_m := hmuscl_b flθ (fun k ↦ (hfl_b k).2.1) x hx1 hx2
  have hflφ_m := hmuscl_b flφ (fun k ↦ (hfl_b k).2.2) x hx1 hx2
  have hwb_21 : (wbRec ε d).2.1 x =
      ησRecStar x + musclRecon2D d.θc d.φc d.dθ d.dφ x flη := by
    rw [hwb_def, wbReconstruct_def, wbFluctuations_def]; dsimp only; ring
  have hwb_221 : (wbRec ε d).2.2.1 x =
      QθRecStar x + musclRecon2D d.θc d.φc d.dθ d.dφ x flθ := by
    rw [hwb_def, wbReconstruct_def, wbFluctuations_def]; dsimp only; ring
  have hwb_2221 : (wbRec ε d).2.2.2.1 x =
      QφRecStar x + musclRecon2D d.θc d.φc d.dθ d.dφ x flφ := by
    rw [hwb_def, wbReconstruct_def, wbFluctuations_def]; dsimp only; ring
  have hpT_eq : (wbRec ε d).2.2.2.2.1 x = (wbRec ε d).2.1 x := by
    rw [hwb_def, wbReconstruct_def]; dsimp only; rw [musclRecon2D_zero, add_zero]
  have hw0_vec : w0 ε x = ![awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 * sigmaCoord x.2,
      awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 * sigmaCoord x.2 *
        awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2,
      awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 *
        awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2] :=
    fin3_ext' (by dsimp only [w0]; rw [awbState2_zero]; rfl)
      (by dsimp only [w0]; rw [awbState2_one]; rfl)
      (by dsimp only [w0]; rw [awbState2_two]; rfl)
  have hvals := awb2_pt_vals H0 (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2)
    (sigmaCoord x.2) (awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2)
    (awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2) (ησ0 ε x) (Δη x)
    ((wbRec ε d).2.1 x) ((wbRec ε d).2.2.1 x) ((wbRec ε d).2.2.2.1 x)
    ((wbRec ε d).2.2.2.2.1 x)
    (musclRecon2D d.θc d.φc d.dθ d.dφ x flη) (musclRecon2D d.θc d.φc d.dθ d.dφ x flθ)
    (musclRecon2D d.θc d.φc d.dθ d.dφ x flφ) Mv Cη Bfl Cmuscl |ε|
    (abs_nonneg _) hε1 (by linarith [hσ_pos, hσi]) hσ_le1 hMv hCη rfl hCmuscl
    hb.2.2.2.2.2.1 hb.2.2.2.2.2.2 (by dsimp only [ησ0]; rw [awbEtaSigma2_def])
    (by rw [hwb_21, hησ_eq x])
    (by rw [hwb_221, hQθ_eq x]; dsimp only [w0]; rw [awbState2_one])
    (by rw [hwb_2221, hQφ_eq x]; dsimp only [w0]; rw [awbState2_two])
    hpT_eq (hΔη_b x hx1 hx2) hflη_m hflθ_m hflφ_m
  have hpT_err : |(wbRec ε d).2.2.2.2.1 x - ησ0 ε x| ≤ Cval * |ε| ^ 3 := hvals.1
  have hwR_err : ‖![(wbRec ε d).2.1 x + H0 * sigmaCoord x.2, (wbRec ε d).2.2.1 x,
      (wbRec ε d).2.2.2.1 x] - w0 ε x‖ ≤ Cval * |ε| ^ 3 := by
    rw [hw0_vec]; exact hvals.2
  have hpT_fun : ∀ y, (wbRec ε d).2.2.2.2.1 y =
      awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 θi φi y + Δη y * sigmaCoord y.2 +
        musclRecon2D d.θc d.φc d.dθ d.dφ y flη := fun y ↦ by
    rw [hwb_def, wbReconstruct_def, wbFluctuations_def]; dsimp only
    rw [musclRecon2D_zero, add_zero, add_comm, hησ_eq y]
  have hd_errs := awb2_deriv_errs P d hi H0 u0 u1 u2 v0 v1 θi φi ε u0' v0' KΔ KΔ0 Mv Cη Msl
    hKΔ0 hMv hCη hε1 rfl rfl hKΔ (wbRec ε d).2.2.2.2.1 Δη flη (fun _ ↦ rfl) hpT_fun x
    (hΔη_b x hx1 hx2) hb.2.2.2.2.2.1 hb.2.2.2.2.2.2 hflη_sl.1 hflη_sl.2
  exact ⟨hσ_pos, hσ_le1, hw0_lo, hw0_1, hw0_2, hwR_err, hpT_err, hd_errs.1, hd_errs.2⟩

/-! ### 2. End-to-End 4-Edge Mesh-Coupled MUSCL Asymptotic Well-Balancing -/

private lemma awb2_etaSigma0_deriv_bounds (P : SphericalParams)
    (θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (_hcφ : 0 < cφ) (hhi : 0 < hi)
    (u0 u1 u2 v0 v1 : ℝ) (ε : ℝ) (hε1 : |ε| ≤ 1)
    (y : ℝ × ℝ) (hy1 : |y.1 - θi| ≤ 2 * max cθ cφ) (hy2 : |y.2 - φi| ≤ 2 * max cθ cφ)
    (hεη : |ε| ≤ hi / (2 * ((P.R * (2 * |P.Ω|) / P.g) *
      (|u0| * (2 * max cθ cφ) + (|u2| / 2) * (2 * max cθ cφ) ^ 2 + |v0| * (2 * max cθ cφ) +
        (|v1| / 2) * (2 * max cθ cφ) ^ 2 + |u1| * (2 * max cθ cφ) * (2 * max cθ cφ)) + 1))) :
    let C0 := max cθ cφ
    let Mv := |u0| + |v0| + (2 * |u1| + |u2| + |v1|) * (2 * C0)
    let Mref := (P.R * (2 * |P.Ω|) / P.g) * Mv + ((3 / 2 : ℝ) * hi + |H0|)
    let w0 := awbState2 P hi ε u0 u1 u2 v0 v1 θi φi
    let ησ0 := awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 θi φi
    |w0 y 0| ≤ (3 / 2) * hi + |H0| ∧ |ησ0 y| ≤ (3 / 2) * hi + |H0| ∧
      |deriv (fun θ' ↦ ησ0 (θ', y.2)) y.1| ≤ Mref ∧
      |deriv (fun φ' ↦ ησ0 (y.1, φ')) y.2| ≤ Mref := by
  intro C0 Mv Mref w0 ησ0
  have hR := P.hR; have hg := P.hg
  have hC0 : 0 < C0 := hcθ.trans_le (le_max_left _ _)
  let Mη : ℝ := (P.R * (2 * |P.Ω|) / P.g) *
    (|u0| * (2 * C0) + (|u2| / 2) * (2 * C0) ^ 2 + |v0| * (2 * C0) +
      (|v1| / 2) * (2 * C0) ^ 2 + |u1| * (2 * C0) * (2 * C0))
  have hMη : 0 ≤ Mη := by positivity
  have hMv : 0 ≤ Mv := by positivity
  have hη_b : |awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 - hi| ≤ Mη * |ε| := by
    rw [awbHeight2_eq_add_eps, add_sub_cancel_left, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [localEta2_def]
    rw [zero_sub, abs_neg, abs_mul, abs_div, abs_of_pos hg, abs_mul, abs_of_pos hR]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · rw [coriolisParam_def, abs_mul, abs_mul, abs_of_pos two_pos]
      have hs : 2 * |P.Ω| * |Real.sin φi| ≤ 2 * |P.Ω| :=
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (mul_one _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hR.le) hg.le
    · have ht1 := abs_add_le (u0 * (y.2 - φi) + u2 / 2 * (y.2 - φi) ^ 2 -
        v0 * (y.1 - θi) - v1 / 2 * (y.1 - θi) ^ 2) (u1 * (y.1 - θi) * (y.2 - φi))
      have ht2 := abs_sub (u0 * (y.2 - φi) + u2 / 2 * (y.2 - φi) ^ 2 -
        v0 * (y.1 - θi)) (v1 / 2 * (y.1 - θi) ^ 2)
      have ht3 := abs_sub (u0 * (y.2 - φi) + u2 / 2 * (y.2 - φi) ^ 2) (v0 * (y.1 - θi))
      have ht4 := abs_add_le (u0 * (y.2 - φi)) (u2 / 2 * (y.2 - φi) ^ 2)
      have ha1 : |u0 * (y.2 - φi)| ≤ |u0| * (2 * C0) := by rw [abs_mul]; gcongr
      have ha2 : |u2 / 2 * (y.2 - φi) ^ 2| ≤ |u2| / 2 * (2 * C0) ^ 2 := by
        rw [abs_mul, abs_div, abs_two, abs_pow]; gcongr
      have ha3 : |v0 * (y.1 - θi)| ≤ |v0| * (2 * C0) := by rw [abs_mul]; gcongr
      have ha4 : |v1 / 2 * (y.1 - θi) ^ 2| ≤ |v1| / 2 * (2 * C0) ^ 2 := by
        rw [abs_mul, abs_div, abs_two, abs_pow]; gcongr
      have ha5 : |u1 * (y.1 - θi) * (y.2 - φi)| ≤ |u1| * (2 * C0) * (2 * C0) := by
        rw [abs_mul, abs_mul]; gcongr
      linarith
  have hh_half : |awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 - hi| ≤ hi / 2 := by
    calc _ ≤ Mη * |ε| := hη_b
      _ ≤ (Mη + 1) * |ε| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (Mη + 1) * (hi / (2 * (Mη + 1))) := mul_le_mul_of_nonneg_left hεη (by positivity)
      _ = hi / 2 := by field_simp
  have hh_le : |awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2| ≤ (3 / 2) * hi := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hh_half).1, (abs_le.mp hh_half).2]
  have hσ1 : |sigmaCoord y.2| ≤ 1 := by rw [sigmaCoord_def]; exact Real.abs_cos_le_one _
  have hw0_bnd : |w0 y 0| ≤ (3 / 2) * hi + |H0| := by
    dsimp only [w0]; rw [awbState2_zero, abs_mul]
    exact ((mul_le_mul hh_le hσ1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)).trans
      (by linarith [abs_nonneg H0])
  have hησ_bnd : |ησ0 y| ≤ (3 / 2) * hi + |H0| := by
    dsimp only [ησ0]; rw [awbEtaSigma2_def, abs_mul]
    have hs : |awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 - H0| ≤ (3 / 2) * hi + |H0| :=
      (abs_sub _ _).trans (by linarith)
    exact (mul_le_mul hs hσ1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hu_le : |awbVelTheta2 ε u0 u1 u2 θi φi y.1 y.2| ≤ Mv := by
    rw [awbVelTheta2_def, localVelTheta2_def, abs_mul]
    refine (mul_le_mul hε1 ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht := (abs_add_le (u0 + u1 * (y.1 - θi)) (u2 * (y.2 - φi))).trans
      (add_le_add (abs_add_le u0 (u1 * (y.1 - θi))) le_rfl)
    have hb1 : |u1 * (y.1 - θi)| ≤ |u1| * (2 * C0) := by rw [abs_mul]; gcongr
    have hb2 : |u2 * (y.2 - φi)| ≤ |u2| * (2 * C0) := by rw [abs_mul]; gcongr
    have hn : 0 ≤ (|u1| + |v1|) * (2 * C0) := by positivity
    dsimp only [Mv]; linarith [abs_nonneg v0]
  have hv_le : |awbSigmaVelPhi2 ε v0 v1 u1 θi φi y.1 y.2| ≤ Mv := by
    rw [awbSigmaVelPhi2_def, localSigmaVelPhi2_def, abs_mul]
    refine (mul_le_mul hε1 ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht := (abs_sub (v0 + v1 * (y.1 - θi)) (u1 * (y.2 - φi))).trans
      (add_le_add (abs_add_le v0 (v1 * (y.1 - θi))) le_rfl)
    have hb1 : |v1 * (y.1 - θi)| ≤ |v1| * (2 * C0) := by rw [abs_mul]; gcongr
    have hb2 : |u1 * (y.2 - φi)| ≤ |u1| * (2 * C0) := by rw [abs_mul]; gcongr
    have hn : 0 ≤ (|u1| + |u2|) * (2 * C0) := by positivity
    dsimp only [Mv]; linarith [abs_nonneg u0]
  have hf_le : |coriolisParam P.Ω φi| ≤ 2 * |P.Ω| := by
    rw [coriolisParam_def, abs_mul, abs_mul, abs_of_pos two_pos]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φi) (by positivity)).trans_eq (mul_one _)
  obtain ⟨hid1, hid2, _⟩ := awb2_geostrophic_identities P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2
  have hdθ_bnd : |deriv (fun θ' ↦ ησ0 (θ', y.2)) y.1| ≤ Mref := by
    have hdiff := (awbHeight2_differentiableAt_theta P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2).sub_const
      H0
    have h1 : deriv (fun θ' ↦ ησ0 (θ', y.2)) y.1 =
        deriv (fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' y.2 - H0) y.1 *
          sigmaCoord y.2 := by
      have hs : (fun θ' ↦ ησ0 (θ', y.2)) = fun θ' ↦
          (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' y.2 - H0) * sigmaCoord y.2 :=
        funext fun θ' ↦ awbEtaSigma2_def ..
      rw [hs]; exact (hdiff.hasDerivAt.mul_const (sigmaCoord y.2)).deriv
    have h2 : deriv (fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' y.2 - H0) y.1 =
        (P.R * coriolisParam P.Ω φi / P.g) * awbSigmaVelPhi2 ε v0 v1 u1 θi φi y.1 y.2 := by
      rw [deriv_sub_const H0]; field_simp [hg.ne']; linarith [hid2]
    rw [h1, h2, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hR, abs_of_pos hg]
    calc _ ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv * 1 := by gcongr
      _ ≤ Mref := by dsimp only [Mref]; linarith [hhi, abs_nonneg H0]
  have hdφ_bnd : |deriv (fun φ' ↦ ησ0 (y.1, φ')) y.2| ≤ Mref := by
    have hdiff := (awbHeight2_differentiableAt_phi P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2).sub_const
      H0
    have hcos : HasDerivAt sigmaCoord (-Real.sin y.2) y.2 := by
      rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos y.2
    have h1 : deriv (fun φ' ↦ ησ0 (y.1, φ')) y.2 =
        deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 φ' - H0) y.2 *
          sigmaCoord y.2 +
          (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 - H0) * (-Real.sin y.2) := by
      have hs : (fun φ' ↦ ησ0 (y.1, φ')) = fun φ' ↦
          (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 φ' - H0) * sigmaCoord φ' :=
        funext fun φ' ↦ awbEtaSigma2_def ..
      rw [hs]; exact (hdiff.hasDerivAt.fun_mul hcos).deriv
    have h2 : deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 φ' - H0) y.2 =
        -(P.R * coriolisParam P.Ω φi / P.g) * awbVelTheta2 ε u0 u1 u2 θi φi y.1 y.2 := by
      rw [deriv_sub_const H0]; field_simp [hg.ne']; linarith [hid1]
    rw [h1, h2]
    have t1 : |-(P.R * coriolisParam P.Ω φi / P.g) *
        awbVelTheta2 ε u0 u1 u2 θi φi y.1 y.2 * sigmaCoord y.2| ≤
        (P.R * (2 * |P.Ω|) / P.g) * Mv := by
      rw [abs_mul, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hR, abs_of_pos hg]
      exact (mul_le_mul (mul_le_mul (by gcongr) hu_le (abs_nonneg _) (by positivity)) hσ1
        (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have t2 : |(awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi y.1 y.2 - H0) * (-Real.sin y.2)| ≤
        (3 / 2) * hi + |H0| := by
      rw [abs_mul, abs_neg]
      exact (mul_le_mul ((abs_sub _ _).trans (by linarith)) (Real.abs_sin_le_one _)
        (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact (abs_add_le _ _).trans (by dsimp only [Mref]; linarith)
  exact ⟨hw0_bnd, hησ_bnd, hdθ_bnd, hdφ_bnd⟩

private lemma lower_depth_of_pert' {a b c hMin Cval r3 : ℝ}
    (h1 : 2 * hMin ≤ a) (h2 : |b - a| ≤ Cval * r3) (h3 : Cval * r3 ≤ hMin) (hc : c = hMin) :
    c ≤ b := by
  have hb := (abs_le.mp h2).1
  linarith only [h1, hb, h3, hc]

/-- End-to-end 4-edge genuine-neighbor second-order MUSCL asymptotic well-balancing on
`nhdsWithin 0 {0}ᶜ` under mesh-Rossby coupling `meshCoupledCell` (`dθ = cθ * |ε|`,
`dφ = cφ * |ε|`), normalized constant atmospheric pressure ($p^a \equiv 0$, so literal Step 5
`.2.2.2.2.1` equals $p_{\eta_\sigma}$), literal Step 1 `phσ` in `pCell`, and genuine
neighbor-cell MUSCL reconstructions on all four edges `neighborCell (cm ε) dir`. -/
theorem awbOrder2_endToEnd_muscl_meshCoupled_isBigO_within (P : SphericalParams)
    (Pvisc : Polynomial ℝ) (θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi) (u0 u1 u2 v0 v1 : ℝ) :
    musclAwb2MeshCoupledRHS P Pvisc θi φi cθ cφ hi H0 hcθ hcφ u0 u1 u2 v0 v1
      =O[nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)] (fun ε ↦ ε ^ 2) := by
  let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ
  obtain ⟨δ, Cval, Cgrad, Cmom, hδ, hCval, hCgrad, hCmom, hcell⟩ :=
    musclAwb2_cell_approx P θi φi cθ cφ hi H0 hcθ hcφ hhi hσi u0 u1 u2 v0 v1
  let C0 := max cθ cφ
  have hC0 : 0 < C0 := hcθ.trans_le (le_max_left _ _)
  let Mv := |u0| + |v0| + (2 * |u1| + |u2| + |v1|) * (2 * C0)
  let Mη : ℝ := (P.R * (2 * |P.Ω|) / P.g) *
    (|u0| * (2 * C0) + (|u2| / 2) * (2 * C0) ^ 2 + |v0| * (2 * C0) +
      (|v1| / 2) * (2 * C0) ^ 2 + |u1| * (2 * C0) * (2 * C0))
  have hMη : 0 ≤ Mη := by have := P.hR; have := P.hg; positivity
  let Mref := (P.R * (2 * |P.Ω|) / P.g) * Mv + ((3 / 2 : ℝ) * hi + |H0|)
  have hMref : 0 ≤ Mref := by have := P.hR; have := P.hg; positivity
  let σMin : ℝ := sigmaCoord φi / 2
  let σMax : ℝ := 1
  have hσMin : 0 < σMin := by dsimp only [σMin]; positivity
  have hσMax : σMin ≤ σMax := by
    have hcos : sigmaCoord φi ≤ 1 := by rw [sigmaCoord_def]; exact Real.cos_le_one _
    dsimp only [σMin, σMax]; linarith
  let hMin : ℝ := (hi / 4) * σMin
  have hhMin : 0 < hMin := mul_pos (by positivity) hσMin
  let δ₀ : ℝ := P.g * hMin / 2
  have hδ₀ : 0 < δ₀ := by have := P.hg; positivity
  let M0 : ℝ := max ((3 / 2 : ℝ) * hi + |H0|) (max Cmom Mref)
  have hM0 : 0 ≤ M0 := (le_max_right _ _).trans' ((le_max_right _ _).trans' hMref)
  let M : ℝ := M0 + Cval + Cgrad
  have hM : 0 ≤ M := by positivity
  obtain ⟨Cedge, Cvol, hCedge, hCvol, hpert⟩ :=
    semidiscreteRHSOrder2_perturbation_bound P Pvisc σMin σMax hMin M δ₀ 1
      hσMin hσMax hhMin hδ₀ hM zero_le_one
  let cLo : ℝ := min cθ cφ
  have hcLo : 0 < cLo := lt_min hcθ hcφ
  let Kdiff : ℝ := Cedge * (Cval / cLo) + Cvol * (Cval + Cgrad)
  let δ1 : ℝ := min δ (min 1 (min (min (1 / (2 * C0)) (hi / (2 * (Mη + 1))))
    (min (hMin / (Cval + 1)) (hMin * min 1 (P.g * hMin / 2) / (2 * (Cmom + Cval) + 1)))))
  have hδ1 : 0 < δ1 := by
    have := P.hg
    refine lt_min hδ (lt_min zero_lt_one (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (div_pos (mul_pos hhMin (lt_min zero_lt_one (by positivity)))
        (by positivity)))))
  have hdiff_O :
      (fun ε : ℝ ↦
        musclAwb2MeshCoupledRHS P Pvisc θi φi cθ cφ hi H0 hcθ hcφ u0 u1 u2 v0 v1 ε -
        (let w0 := awbState2 P hi ε u0 u1 u2 v0 v1 θi φi
         let ησ0 := awbTildeEtaSigma2 P hi H0 0 ε u0 u1 u2 v0 v1 θi φi
         semidiscreteRHSOrder2 P Pvisc (cm ε) (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
           (fun _ ↦ w0) (fun _ ↦ w0) (fun _ ↦ ησ0) (fun _ ↦ ησ0) w0 ησ0
           (fun x ↦ deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1)
           (fun x ↦ deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2)))
        =O[nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)] (fun ε ↦ ε ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Kdiff, ?_⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ1, hδ1, fun ε hε_ball hε_ne ↦ ?_⟩
    have hε0 : ε ≠ 0 := hε_ne
    rw [Real.dist_0_eq_abs] at hε_ball
    have hε_le : |ε| ≤ δ1 := hε_ball.le
    have hεδ : |ε| ≤ δ := hε_le.trans (min_le_left _ _)
    have hε1 : |ε| ≤ 1 := (hε_le.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hε_η : |ε| ≤ hi / (2 * (Mη + 1)) :=
      (((hε_le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_left _ _)).trans (min_le_right _ _)
    have hε_h : |ε| ≤ hMin / (Cval + 1) :=
      (((hε_le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _)
    have hε_gap : |ε| ≤ hMin * min 1 (P.g * hMin / 2) / (2 * (Cmom + Cval) + 1) :=
      (((hε_le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans (min_le_right _ _)
    have hr_pos : 0 < |ε| := abs_pos.mpr hε0
    have hr3_le1 : |ε| ^ 3 ≤ |ε| := by
      calc |ε| ^ 3 = |ε| * |ε| ^ 2 := by ring
        _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hε1) (abs_nonneg _)
        _ = |ε| := mul_one _
    have hr3_le2 : |ε| ^ 3 ≤ |ε| ^ 2 := by
      calc |ε| ^ 3 = |ε| ^ 2 * |ε| := by ring
        _ ≤ |ε| ^ 2 * 1 := mul_le_mul_of_nonneg_left hε1 (sq_nonneg _)
        _ = |ε| ^ 2 := mul_one _
    have hCval_h : Cval * |ε| ^ 3 ≤ hMin := by
      have h1 : Cval * |ε| ^ 3 ≤ (Cval + 1) * |ε| :=
        mul_le_mul (by linarith only [hCval]) hr3_le1 (pow_nonneg (abs_nonneg _) 3) (by positivity)
      calc Cval * |ε| ^ 3 ≤ (Cval + 1) * |ε| := h1
        _ ≤ (Cval + 1) * (hMin / (Cval + 1)) := mul_le_mul_of_nonneg_left hε_h (by positivity)
        _ = hMin := mul_div_cancel₀ _ (by positivity)
    have hCval_1 : Cval * |ε| ^ 3 ≤ Cval :=
      (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hε1) hCval).trans_eq (mul_one _)
    have hCgrad_1 : Cgrad * |ε| ^ 2 ≤ Cgrad :=
      (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hε1) hCgrad).trans_eq (mul_one _)
    let wb := musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1
    let wRec : CartesianCell2D → ℝ × ℝ → Fin 3 → ℝ := fun d x ↦
      ![(wb d ε).2.1 x + H0 * sigmaCoord x.2, (wb d ε).2.2.1 x, (wb d ε).2.2.2.1 x]
    let pTilde : CartesianCell2D → ℝ × ℝ → ℝ := fun d ↦ (wb d ε).2.2.2.2.1
    let pCell : ℝ × ℝ → Fin 3 → ℝ := fun x ↦
      ![(wb (cm ε) ε).1 x, (wb (cm ε) ε).2.2.1 x, (wb (cm ε) ε).2.2.2.1 x]
    let w0 := awbState2 P hi ε u0 u1 u2 v0 v1 θi φi
    let ησ0 := awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 θi φi
    have hη_eq : awbTildeEtaSigma2 P hi H0 0 ε u0 u1 u2 v0 v1 θi φi = ησ0 := by
      ext x; dsimp only [ησ0]; rw [awbTildeEtaSigma2_def, awbEtaSigma2_def]; simp
    dsimp only
    rw [musclAwb2MeshCoupledRHS_def, hη_eq]
    have hcenter_θ : |(cm ε).θc - θi| ≤ (cm ε).dθ := by
      rw [meshCoupledCell_θc, sub_self, abs_zero]; exact (cm ε).hdθ.le
    have hcenter_φ : |(cm ε).φc - φi| ≤ (cm ε).dφ := by
      rw [meshCoupledCell_φc, sub_self, abs_zero]; exact (cm ε).hdφ.le
    have hdθ_le_C0 : (cm ε).dθ ≤ C0 := by
      rw [meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0]
      calc cθ * |ε| ≤ C0 * |ε| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ C0 * 1 := mul_le_mul_of_nonneg_left hε1 hC0.le
        _ = C0 := mul_one _
    have hdφ_le_C0 : (cm ε).dφ ≤ C0 := by
      rw [meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0]
      calc cφ * |ε| ≤ C0 * |ε| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
        _ ≤ C0 * 1 := mul_le_mul_of_nonneg_left hε1 hC0.le
        _ = C0 := mul_one _
    have hgap : (2 * ((Cmom + Cval) * |ε|) / hMin) ^ 2 + δ₀ ≤ P.g * hMin / σMax := by
      have hm_le : 2 * ((Cmom + Cval) * |ε|) / hMin ≤ min 1 (P.g * hMin / 2) := by
        have hmul : (2 * (Cmom + Cval) + 1) * |ε| ≤ hMin * min 1 (P.g * hMin / 2) := by
          calc (2 * (Cmom + Cval) + 1) * |ε|
              ≤ (2 * (Cmom + Cval) + 1) * (hMin * min 1 (P.g * hMin / 2) /
                  (2 * (Cmom + Cval) + 1)) := mul_le_mul_of_nonneg_left hε_gap (by positivity)
            _ = hMin * min 1 (P.g * hMin / 2) := mul_div_cancel₀ _ (by positivity)
        have h1 : 2 * ((Cmom + Cval) * |ε|) ≤ (2 * (Cmom + Cval) + 1) * |ε| := by
          linarith only [abs_nonneg ε]
        exact (div_le_iff₀ hhMin).mpr ((h1.trans hmul).trans_eq (mul_comm _ _))
      have hsq : (2 * ((Cmom + Cval) * |ε|) / hMin) ^ 2 ≤
          2 * ((Cmom + Cval) * |ε|) / hMin := by
        calc _ = (2 * ((Cmom + Cval) * |ε|) / hMin) * (2 * ((Cmom + Cval) * |ε|) / hMin) := sq _
          _ ≤ 1 * (2 * ((Cmom + Cval) * |ε|) / hMin) :=
              mul_le_mul_of_nonneg_right (hm_le.trans (min_le_left _ _)) (by positivity)
          _ = 2 * ((Cmom + Cval) * |ε|) / hMin := one_mul _
      have hmin2 : 2 * ((Cmom + Cval) * |ε|) / hMin ≤ P.g * hMin / 2 :=
        hm_le.trans (min_le_right _ _)
      dsimp only [δ₀, σMax]; rw [div_one]; linarith only [hsq, hmin2]
    have hhi2_hMin : 2 * hMin = (hi / 2) * (sigmaCoord φi / 2) := by
      dsimp only [hMin, σMin]; ring
    have hedge : ∀ dir : NeighborDir,
        let γ := edgeMidpoint (cm ε) dir
        sigmaCoord γ.2 ∈ Set.Icc σMin σMax ∧
        hMin ≤ wRec (cm ε) γ 0 ∧ hMin ≤ wRec (neighborCell (cm ε) dir) γ 0 ∧ hMin ≤ w0 γ 0 ∧
        ‖wRec (cm ε) γ‖ ≤ M ∧ ‖wRec (neighborCell (cm ε) dir) γ‖ ≤ M ∧ ‖w0 γ‖ ≤ M ∧
        δ₀ ≤ |P.g * (wRec (cm ε) γ 0 + wRec (neighborCell (cm ε) dir) γ 0) /
            (2 * sigmaCoord γ.2) -
          roeU1 (rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2 (sigmaCoord γ.2)) *ᵥ
              wRec (cm ε) γ)
            (rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2 (sigmaCoord γ.2)) *ᵥ
              wRec (neighborCell (cm ε) dir) γ) ^ 2| ∧
        ‖wRec (cm ε) γ - w0 γ‖ ≤ Cval * |ε| ^ 3 ∧
        ‖wRec (neighborCell (cm ε) dir) γ - w0 γ‖ ≤ Cval * |ε| ^ 3 ∧
        |pTilde (cm ε) γ - ησ0 γ| ≤ Cval * |ε| ^ 3 ∧
        |pTilde (neighborCell (cm ε) dir) γ - ησ0 γ| ≤ Cval * |ε| ^ 3 := by
      intro dir γ
      have hgd := edgeMidpoint_dist' (cm ε) dir
      have hnb := neighborCell_center_dist' (cm ε) dir
      have hnb_θ : |(neighborCell (cm ε) dir).θc - θi| ≤ (cm ε).dθ := by
        rw [← meshCoupledCell_θc θi φi cθ cφ hcθ hcφ ε]; exact hnb.1
      have hnb_φ : |(neighborCell (cm ε) dir).φc - φi| ≤ (cm ε).dφ := by
        rw [← meshCoupledCell_φc θi φi cθ cφ hcθ hcφ ε]; exact hnb.2.1
      have hcγ := (hcell ε hε0 hεδ (cm ε) rfl rfl hcenter_θ hcenter_φ).2 γ hgd.1 hgd.2.1
      have hnγ := (hcell ε hε0 hεδ (neighborCell (cm ε) dir) hnb.2.2.1 hnb.2.2.2 hnb_θ hnb_φ).2 γ
        hgd.2.2.1 hgd.2.2.2
      dsimp only at hcγ hnγ
      have hγ2_θ : |γ.1 - θi| ≤ 2 * C0 := by
        rw [← meshCoupledCell_θc θi φi cθ cφ hcθ hcφ ε]
        exact hgd.1.trans (hdθ_le_C0.trans (by linarith [hC0]))
      have hγ2_φ : |γ.2 - φi| ≤ 2 * C0 := by
        rw [← meshCoupledCell_φc θi φi cθ cφ hcθ hcφ ε]
        exact hgd.2.1.trans (hdφ_le_C0.trans (by linarith [hC0]))
      have hbox_γ := awb2_etaSigma0_deriv_bounds P θi φi cθ cφ hi H0 hcθ hcφ hhi u0 u1 u2 v0 v1
        ε hε1 γ hγ2_θ hγ2_φ hε_η
      have hw0_M0 : ‖w0 γ‖ ≤ M0 := by
        rw [pi_norm_le_iff_of_nonneg hM0]
        intro j; rw [Real.norm_eq_abs]; fin_cases j
        · exact hbox_γ.1.trans (le_max_left _ _)
        · exact hcγ.2.2.2.1.trans
            ((mul_le_mul_of_nonneg_left hε1 hCmom).trans_eq (mul_one _) |>.trans
            ((le_max_left _ _).trans (le_max_right _ _)))
        · exact hcγ.2.2.2.2.1.trans
            ((mul_le_mul_of_nonneg_left hε1 hCmom).trans_eq (mul_one _) |>.trans
            ((le_max_left _ _).trans (le_max_right _ _)))
      have hw0_M : ‖w0 γ‖ ≤ M := hw0_M0.trans (by dsimp only [M]; linarith only [hCval, hCgrad])
      have hw0_2h : 2 * hMin ≤ w0 γ 0 := hhi2_hMin.symm ▸ hcγ.2.2.1
      have hw0_lo : hMin ≤ w0 γ 0 := (by linarith only [hhMin] : hMin ≤ 2 * hMin).trans hw0_2h
      have hwC_lo : hMin ≤ wRec (cm ε) γ 0 :=
        lower_depth_of_pert' hw0_2h
          ((norm_le_pi_norm (wRec (cm ε) γ - w0 γ) 0).trans hcγ.2.2.2.2.2.1) hCval_h rfl
      have hwN_lo : hMin ≤ wRec (neighborCell (cm ε) dir) γ 0 :=
        lower_depth_of_pert' hw0_2h
          ((norm_le_pi_norm (wRec (neighborCell (cm ε) dir) γ - w0 γ) 0).trans hnγ.2.2.2.2.2.1)
          hCval_h rfl
      have hwC_M : ‖wRec (cm ε) γ‖ ≤ M := by
        have ht := norm_add_le (wRec (cm ε) γ - w0 γ) (w0 γ)
        rw [sub_add_cancel] at ht
        exact ht.trans (by dsimp only [M]; linarith only [hcγ.2.2.2.2.2.1, hw0_M0, hCval_1, hCgrad])
      have hwN_M : ‖wRec (neighborCell (cm ε) dir) γ‖ ≤ M := by
        have ht := norm_add_le (wRec (neighborCell (cm ε) dir) γ - w0 γ) (w0 γ)
        rw [sub_add_cancel] at ht
        exact ht.trans (by dsimp only [M]; linarith only [hnγ.2.2.2.2.2.1, hw0_M0, hCval_1, hCgrad])
      have hm_bnd (d : CartesianCell2D)
          (hnorm : ‖wRec d γ - w0 γ‖ ≤ Cval * |ε| ^ 3) :
          |wRec d γ 1| ≤ (Cmom + Cval) * |ε| ∧ |wRec d γ 2| ≤ (Cmom + Cval) * |ε| := by
        constructor
        · have hd1 : |wRec d γ 1 - w0 γ 1| ≤ Cval * |ε| ^ 3 :=
            (norm_le_pi_norm (wRec d γ - w0 γ) 1).trans hnorm
          have ht := abs_add_le (wRec d γ 1 - w0 γ 1) (w0 γ 1)
          rw [sub_add_cancel] at ht
          calc |wRec d γ 1| ≤ Cval * |ε| ^ 3 + Cmom * |ε| :=
                ht.trans (add_le_add hd1 hcγ.2.2.2.1)
            _ ≤ Cval * |ε| + Cmom * |ε| := by gcongr
            _ = (Cmom + Cval) * |ε| := by ring
        · have hd2 : |wRec d γ 2 - w0 γ 2| ≤ Cval * |ε| ^ 3 :=
            (norm_le_pi_norm (wRec d γ - w0 γ) 2).trans hnorm
          have ht := abs_add_le (wRec d γ 2 - w0 γ 2) (w0 γ 2)
          rw [sub_add_cancel] at ht
          calc |wRec d γ 2| ≤ Cval * |ε| ^ 3 + Cmom * |ε| :=
                ht.trans (add_le_add hd2 hcγ.2.2.2.2.1)
            _ ≤ Cval * |ε| + Cmom * |ε| := by gcongr
            _ = (Cmom + Cval) * |ε| := by ring
      have hmC := hm_bnd (cm ε) hcγ.2.2.2.2.2.1
      have hmN := hm_bnd (neighborCell (cm ε) dir) hnγ.2.2.2.2.2.1
      have hns := nonSonic_of_small_momentum P.g σMin σMax (sigmaCoord γ.2) hMin δ₀
        ((Cmom + Cval) * |ε|) (edgeNormal dir) (wRec (cm ε) γ)
        (wRec (neighborCell (cm ε) dir) γ) ⟨hcγ.1, hcγ.2.1⟩ hσMin P.hg hhMin hwC_lo hwN_lo
        hmC.1 hmC.2 hmN.1 hmN.2 (edgeNormal_ne_zero dir) hgap
      exact ⟨⟨hcγ.1, hcγ.2.1⟩, hwC_lo, hwN_lo, hw0_lo, hwC_M, hwN_M, hw0_M, hns,
        hcγ.2.2.2.2.2.1, hnγ.2.2.2.2.2.1, hcγ.2.2.2.2.2.2.1, hnγ.2.2.2.2.2.2.1⟩
    have hvol :
        let x := ((cm ε).θc, (cm ε).φc)
        sigmaCoord x.2 ∈ Set.Icc σMin σMax ∧ |-Real.sin x.2| ≤ 1 ∧
        hMin ≤ pCell x 0 ∧ hMin ≤ w0 x 0 ∧ ‖pCell x‖ ≤ M ∧ ‖w0 x‖ ≤ M ∧
        |pTilde (cm ε) x| ≤ M ∧ |ησ0 x| ≤ M ∧
        |deriv (fun θ' ↦ pTilde (cm ε) (θ', x.2)) x.1| ≤ M ∧
        |deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ M ∧
        |deriv (fun φ' ↦ pTilde (cm ε) (x.1, φ')) x.2| ≤ M ∧
        |deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ M ∧
        ‖pCell x - w0 x‖ ≤ Cval * |ε| ^ 3 ∧ |pTilde (cm ε) x - ησ0 x| ≤ Cval * |ε| ^ 3 ∧
        |deriv (fun θ' ↦ pTilde (cm ε) (θ', x.2)) x.1 -
            deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ Cgrad * |ε| ^ 2 ∧
        |deriv (fun φ' ↦ pTilde (cm ε) (x.1, φ')) x.2 -
            deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ Cgrad * |ε| ^ 2 := by
      intro x
      have hcc := hcell ε hε0 hεδ (cm ε) rfl rfl hcenter_θ hcenter_φ
      have hcx := hcc.2 x
        (by dsimp only [x]; rw [sub_self, abs_zero]; exact (cm ε).hdθ.le)
        (by dsimp only [x]; rw [sub_self, abs_zero]; exact (cm ε).hdφ.le)
      dsimp only at hcx
      have hx2_θ : |x.1 - θi| ≤ 2 * C0 := by
        rw [show x.1 = θi from by dsimp only [x, cm]; exact meshCoupledCell_θc _ _ _ _ hcθ hcφ ε,
          sub_self, abs_zero]
        positivity
      have hx2_φ : |x.2 - φi| ≤ 2 * C0 := by
        rw [show x.2 = φi from by dsimp only [x, cm]; exact meshCoupledCell_φc _ _ _ _ hcθ hcφ ε,
          sub_self, abs_zero]
        positivity
      have hbox_x := awb2_etaSigma0_deriv_bounds P θi φi cθ cφ hi H0 hcθ hcφ hhi u0 u1 u2 v0 v1
        ε hε1 x hx2_θ hx2_φ hε_η
      have hw0_M0 : ‖w0 x‖ ≤ M0 := by
        rw [pi_norm_le_iff_of_nonneg hM0]
        intro j; rw [Real.norm_eq_abs]; fin_cases j
        · exact hbox_x.1.trans (le_max_left _ _)
        · exact hcx.2.2.2.1.trans
            ((mul_le_mul_of_nonneg_left hε1 hCmom).trans_eq (mul_one _) |>.trans
            ((le_max_left _ _).trans (le_max_right _ _)))
        · exact hcx.2.2.2.2.1.trans
            ((mul_le_mul_of_nonneg_left hε1 hCmom).trans_eq (mul_one _) |>.trans
            ((le_max_left _ _).trans (le_max_right _ _)))
      have hw0_M : ‖w0 x‖ ≤ M := hw0_M0.trans (by dsimp only [M]; linarith only [hCval, hCgrad])
      have hpCell_0 : pCell x 0 = w0 x 0 := hcc.1
      have hpCell_err : ‖pCell x - w0 x‖ ≤ Cval * |ε| ^ 3 := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j; rw [Pi.sub_apply, Real.norm_eq_abs]; fin_cases j
        · dsimp only [Fin.isValue, Fin.zero_eta]; rw [hpCell_0, sub_self, abs_zero]; positivity
        · exact (norm_le_pi_norm _ 1).trans hcx.2.2.2.2.2.1
        · exact (norm_le_pi_norm _ 2).trans hcx.2.2.2.2.2.1
      have hw0_2h : 2 * hMin ≤ w0 x 0 := hhi2_hMin.symm ▸ hcx.2.2.1
      have hw0_lo : hMin ≤ w0 x 0 := (by linarith only [hhMin] : hMin ≤ 2 * hMin).trans hw0_2h
      have hpCell_lo : hMin ≤ pCell x 0 := by rw [hpCell_0]; exact hw0_lo
      have hpCell_M : ‖pCell x‖ ≤ M := by
        have ht := norm_add_le (pCell x - w0 x) (w0 x)
        rw [sub_add_cancel] at ht
        exact ht.trans (by dsimp only [M]; linarith only [hpCell_err, hw0_M0, hCval_1, hCgrad])
      have hη_M : |ησ0 x| ≤ M := by
        have h1 : |ησ0 x| ≤ M0 := hbox_x.2.1.trans (le_max_left _ _)
        dsimp only [M]; linarith only [h1, hCval, hCgrad]
      have hpT_M : |pTilde (cm ε) x| ≤ M := by
        have ht := abs_add_le (pTilde (cm ε) x - ησ0 x) (ησ0 x)
        rw [sub_add_cancel] at ht
        have h1 : |ησ0 x| ≤ M0 := hbox_x.2.1.trans (le_max_left _ _)
        dsimp only [M]; linarith only [ht, hcx.2.2.2.2.2.2.1, h1, hCval_1, hCgrad]
      have hdθB_M : |deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ M := by
        have h1 : |deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ M0 :=
          hbox_x.2.2.1.trans ((le_max_right Cmom Mref).trans (le_max_right _ _))
        dsimp only [M]; linarith only [h1, hCval, hCgrad]
      have hdφB_M : |deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ M := by
        have h1 : |deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ M0 :=
          hbox_x.2.2.2.trans ((le_max_right Cmom Mref).trans (le_max_right _ _))
        dsimp only [M]; linarith only [h1, hCval, hCgrad]
      have hdθA_M : |deriv (fun θ' ↦ pTilde (cm ε) (θ', x.2)) x.1| ≤ M := by
        have ht := abs_add_le
          (deriv (fun θ' ↦ pTilde (cm ε) (θ', x.2)) x.1 - deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1)
          (deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1)
        rw [sub_add_cancel] at ht
        have h1 : |deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ M0 :=
          hbox_x.2.2.1.trans ((le_max_right Cmom Mref).trans (le_max_right _ _))
        dsimp only [M]; linarith only [ht, hcx.2.2.2.2.2.2.2.1, h1, hCval, hCgrad_1]
      have hdφA_M : |deriv (fun φ' ↦ pTilde (cm ε) (x.1, φ')) x.2| ≤ M := by
        have ht := abs_add_le
          (deriv (fun φ' ↦ pTilde (cm ε) (x.1, φ')) x.2 - deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2)
          (deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2)
        rw [sub_add_cancel] at ht
        have h1 : |deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ M0 :=
          hbox_x.2.2.2.trans ((le_max_right Cmom Mref).trans (le_max_right _ _))
        dsimp only [M]; linarith only [ht, hcx.2.2.2.2.2.2.2.2, h1, hCval, hCgrad_1]
      exact ⟨⟨hcx.1, hcx.2.1⟩, (abs_neg _).trans_le (Real.abs_sin_le_one _),
        hpCell_lo, hw0_lo, hpCell_M, hw0_M, hpT_M, hη_M, hdθA_M, hdθB_M, hdφA_M, hdφB_M,
        hpCell_err, hcx.2.2.2.2.2.2.1, hcx.2.2.2.2.2.2.2.1, hcx.2.2.2.2.2.2.2.2⟩
    have hpb := hpert (cm ε) (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
      (fun _ ↦ wRec (cm ε)) (fun dir ↦ wRec (neighborCell (cm ε) dir))
      (fun _ ↦ pTilde (cm ε)) (fun dir ↦ pTilde (neighborCell (cm ε) dir))
      w0 ησ0 pCell (pTilde (cm ε))
      (fun x ↦ deriv (fun θ' ↦ pTilde (cm ε) (θ', x.2)) x.1)
      (fun x ↦ deriv (fun φ' ↦ pTilde (cm ε) (x.1, φ')) x.2)
      w0 ησ0
      (fun x ↦ deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1)
      (fun x ↦ deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2)
      (Cval * |ε| ^ 3) (Cval * |ε| ^ 3) (Cgrad * |ε| ^ 2)
      (by positivity) (by positivity) (by positivity) hedge hvol
    have hmin_w : min (cm ε).dθ (cm ε).dφ = cLo * |ε| := by
      dsimp only [cm, cLo]
      rw [meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0,
        meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0,
        ← min_mul_of_nonneg _ _ (abs_nonneg ε)]
    have hdiv_w : Cval * |ε| ^ 3 / min (cm ε).dθ (cm ε).dφ = (Cval / cLo) * ε ^ 2 := by
      rw [hmin_w]
      have hesq : |ε| ^ 2 = ε ^ 2 := sq_abs ε
      calc Cval * |ε| ^ 3 / (cLo * |ε|) = (Cval / cLo) * (|ε| ^ 2 * |ε| / |ε|) := by ring
        _ = (Cval / cLo) * |ε| ^ 2 := by rw [mul_div_cancel_right₀ _ hr_pos.ne']
        _ = (Cval / cLo) * ε ^ 2 := by rw [hesq]
    have hvol_w : Cval * |ε| ^ 3 + Cgrad * |ε| ^ 2 ≤ (Cval + Cgrad) * ε ^ 2 := by
      rw [← sq_abs ε]; linarith [mul_le_mul_of_nonneg_left hr3_le2 hCval]
    calc ‖_‖ ≤ Cedge * (Cval * |ε| ^ 3 / min (cm ε).dθ (cm ε).dφ) +
          Cvol * (Cval * |ε| ^ 3 + Cgrad * |ε| ^ 2) := hpb
      _ ≤ Cedge * ((Cval / cLo) * ε ^ 2) + Cvol * ((Cval + Cgrad) * ε ^ 2) := by
          rw [hdiv_w]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hvol_w hCvol)
      _ = Kdiff * ‖ε ^ 2‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]; dsimp only [Kdiff]; ring
  have hexact_O :
      (fun ε : ℝ ↦
        let w0 := awbState2 P hi ε u0 u1 u2 v0 v1 θi φi
        let ησ0 := awbTildeEtaSigma2 P hi H0 0 ε u0 u1 u2 v0 v1 θi φi
        semidiscreteRHSOrder2 P Pvisc (cm ε) (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
          (fun _ ↦ w0) (fun _ ↦ w0) (fun _ ↦ ησ0) (fun _ ↦ ησ0) w0 ησ0
          (fun x ↦ deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1)
          (fun x ↦ deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2))
        =O[nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)] (fun ε ↦ ε ^ 2) :=
    (awbOrder2_meshCoupled_exact_isBigO P Pvisc θi φi cθ cφ hcθ hcφ hσi.ne'
      hi H0 0 u0 u1 u2 v0 v1 hhi).mono nhdsWithin_le_nhds
  simpa only [sub_add_cancel] using hdiff_O.add hexact_O

/-- Full `nhds 0` end-to-end 4-edge genuine-neighbor second-order MUSCL asymptotic well-balancing
under mesh-Rossby coupling `meshCoupledCell`, assuming $\sigma(\varphi) \neq 0$ across
$[\varphi_i - 2 c_\varphi,\, \varphi_i + 2 c_\varphi]$. -/
theorem awbOrder2_endToEnd_muscl_meshCoupled_isBigO (P : SphericalParams)
    (Pvisc : Polynomial ℝ) (θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi)
    (hσ0 : ∀ φ ∈ Set.Icc (φi - 2 * cφ) (φi + 2 * cφ), sigmaCoord φ ≠ 0)
    (u0 u1 u2 v0 v1 : ℝ) :
    musclAwb2MeshCoupledRHS P Pvisc θi φi cθ cφ hi H0 hcθ hcφ u0 u1 u2 v0 v1
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have hwithin := awbOrder2_endToEnd_muscl_meshCoupled_isBigO_within P Pvisc θi φi cθ cφ hi H0
    hcθ hcφ hhi hσi u0 u1 u2 v0 v1
  have hzero := awbOrder2_endToEnd_muscl_meshCoupled_zero_eps_eval P Pvisc θi φi cθ cφ hi H0
    hcθ hcφ hhi u0 u1 u2 v0 v1 hσ0
  rw [Asymptotics.isBigO_iff] at hwithin ⊢
  obtain ⟨C, hC⟩ := hwithin
  rw [eventually_nhdsWithin_iff] at hC
  refine ⟨C, ?_⟩
  filter_upwards [hC] with ε hε
  by_cases hε0 : ε = 0
  · subst hε0; simp [hzero]
  · exact hε hε0

/-! ### 3. Joint Intended-Domain Earth Mid-Latitude Witness -/

/-- Joint intended-domain non-vacuity witness on `earthParams` and `sampleMidlatCell`
($\theta_c = 0$, $\varphi_c = \pi / 4$, $\Delta\theta = \Delta\varphi = \pi / 180$,
$h_i = 4000$, $H_0 = 500$, all-nonzero geostrophic velocity coefficients) establishing every
hypothesis and end-to-end conclusion of `awbOrder2_endToEnd_muscl_meshCoupled_isBigO`
simultaneously. -/
theorem awbOrder2_muscl_meshCoupled_earth_midlat_witness (Pvisc : Polynomial ℝ) :
    let P := earthParams; let c := sampleMidlatCell
    let hi : ℝ := 4000; let H0 : ℝ := 500
    let u0 : ℝ := 1; let u1 : ℝ := 1 / 2; let u2 : ℝ := -1 / 3
    let v0 : ℝ := 2; let v1 : ℝ := 1 / 4
    0 < hi ∧ 0 < sigmaCoord c.φc ∧
      (∀ φ ∈ Set.Icc (c.φc - 2 * c.dφ) (c.φc + 2 * c.dφ), sigmaCoord φ ≠ 0) ∧
      coriolisParam P.Ω c.φc ≠ 0 ∧
      (musclAwb2MeshCoupledRHS P Pvisc c.θc c.φc c.dθ c.dφ hi H0 c.hdθ c.hdφ u0 u1 u2 v0 v1
        =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro P c hi H0 u0 u1 u2 v0 v1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhi : 0 < hi := by norm_num [hi]
  have hσi : 0 < sigmaCoord c.φc :=
    sigmaCoord_pos_of_mem_Ioo ⟨by rw [sampleMidlatCell_φc]; linarith,
      by rw [sampleMidlatCell_φc]; linarith⟩
  have hσ0 : ∀ φ ∈ Set.Icc (c.φc - 2 * c.dφ) (c.φc + 2 * c.dφ), sigmaCoord φ ≠ 0 := by
    intro φ hφ
    rw [Set.mem_Icc, sampleMidlatCell_φc, sampleMidlatCell_dφ] at hφ
    exact sigmaCoord_ne_zero_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcor : coriolisParam P.Ω c.φc ≠ 0 := by
    dsimp only [P, c]; rw [coriolisParam_def, earthParams_Ω, sampleMidlatCell_φc,
      Real.sin_pi_div_four]; positivity
  exact ⟨hhi, hσi, hσ0, hcor,
    awbOrder2_endToEnd_muscl_meshCoupled_isBigO P Pvisc c.θc c.φc c.dθ c.dφ hi H0
      c.hdθ c.hdφ hhi hσi hσ0 u0 u1 u2 v0 v1⟩

end Papers.arxiv_2510_16002
