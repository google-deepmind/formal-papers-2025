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

public import Papers.arxiv_2510_16002.ThirdOrderAWBRemark

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# CWENO-Z Approximation and Quadrature Reproduction Bounds

This module provides reusable third-order CWENO-Z approximation infrastructure for
`EndToEndCWENO`:

1. **CWENO-Z coefficient representation and $2 \times 2$ Gauss quadrature exactness**:
   `cwenoCoeffs2D`, `evalQuadBasis2D_cwenoCoeffs2D`, `gauss2x2_evalQuadBasis2D`, and
   `cwenoOptCoeffs2D_gauss2x2_evalQuadBasis2D`.
2. **Coordinate shifting on the zero-mean $\mathbb{P}_2$ basis**: `shiftQuadCoeffs2D` and
   preservation of `IsDivFreeCoeffs3`.
3. **Bivariate Jiang-Shu smoothness indicator and WENO-Z perturbation bounds**:
   `bivSmoothnessIndicator_quadMvPoly_le`, `cwenoCoeffs2D_sub_opt_le`, and the unified
   cubic-value / quadratic-derivative approximation theorem `cwenoRecon2D_of_quad_plus_err`.
4. **Trigonometric Taylor remainders and CWENO reconstruction of $K \cos\varphi$**:
   `abs_taylor2_le`, `abs_taylor3_le`, `abs_sin_sub_affine_le`, `abs_cos_sub_quad_le`, and
   `cwenoRecon2D_cos_bound`.

## Source correspondence

- `review1_ex_article.tex`: Sections 4.2.1 (`cwenoRecon2D`),
  4.2.3, and 4.2.4 (Remark 2).

## Formalization Notes

None (all results here are proved under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2510_16002

open MeasureTheory NumericalAnalysis.FiniteVolume

/-! ### 1. CWENO-Z Basis Coefficients and $2 \times 2$ Gauss Quadrature Exactness -/

/-- Basis coefficients in the zero-mean $\mathbb{P}_2$ basis produced by nonlinear WENO-Z
blending of `cwenoOptCoeffs2D` and `cwenoDirCoeffs2D`. -/
@[expose] noncomputable def cwenoCoeffs2D (ε τ θi φi dθ dφ : ℝ) (u : Fin 9 → ℝ) : Fin 6 → ℝ :=
  cwenoRecon ε τ cwenoWeights2D (cwenoSmoothness2D θi φi dθ dφ u)
    (cwenoOptCoeffs2D dθ dφ u) (cwenoDirCoeffs2D dθ dφ u)

theorem cwenoCoeffs2D_def (ε τ θi φi dθ dφ : ℝ) (u : Fin 9 → ℝ) :
    cwenoCoeffs2D ε τ θi φi dθ dφ u =
      cwenoRecon ε τ cwenoWeights2D (cwenoSmoothness2D θi φi dθ dφ u)
        (cwenoOptCoeffs2D dθ dφ u) (cwenoDirCoeffs2D dθ dφ u) := rfl

private noncomputable def evalQuadBasisLin (θi φi dθ dφ : ℝ) (x : ℝ × ℝ) :
    (Fin 6 → ℝ) →ₗ[ℝ] ℝ where
  toFun c := evalQuadBasis2D θi φi dθ dφ c x
  map_add' c₁ c₂ := by simp only [evalQuadBasis2D_def, Pi.add_apply]; ring
  map_smul' r c := by simp only [evalQuadBasis2D_def, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- Evaluating `evalQuadBasis2D` on `cwenoCoeffs2D` agrees identically with `cwenoRecon2D`. -/
theorem evalQuadBasis2D_cwenoCoeffs2D (ε τ θi φi dθ dφ : ℝ) (u : Fin 9 → ℝ) (x : ℝ × ℝ) :
    evalQuadBasis2D θi φi dθ dφ (cwenoCoeffs2D ε τ θi φi dθ dφ u) x =
      cwenoRecon2D ε τ θi φi dθ dφ x u := by
  let L := evalQuadBasisLin θi φi dθ dφ x
  have hcw : cwenoRecon2D ε τ θi φi dθ dφ x u =
      cwenoRecon ε τ cwenoWeights2D (cwenoSmoothness2D θi φi dθ dφ u)
        (L (cwenoOptCoeffs2D dθ dφ u)) (fun k ↦ L (cwenoDirCoeffs2D dθ dφ u k)) := by
    rw [cwenoRecon2D_def, cwenoRecon_def, cwenoRecon_def, wenoZBlend_def, wenoZBlend_def]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Fin.cases ?_ (fun j ↦ rfl) k
    simp only [cwenoStencils_zero, cwenoCentral_def, Pi.smul_apply, Pi.sub_apply,
      Finset.sum_apply, smul_eq_mul]
    rfl
  rw [hcw, cwenoCoeffs2D_def]
  change L (cwenoRecon ε τ cwenoWeights2D (cwenoSmoothness2D θi φi dθ dφ u)
    (cwenoOptCoeffs2D dθ dφ u) (cwenoDirCoeffs2D dθ dφ u)) = _
  rw [cwenoRecon_def, wenoZBlend_def, map_sum, cwenoRecon_def, wenoZBlend_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]
  congr 1
  refine Fin.cases ?_ (fun j ↦ rfl) k
  simp only [cwenoStencils_zero, cwenoCentral_def, map_smul, map_sub, map_sum]

/-- Exact $2 \times 2$ Gauss quadrature evaluation of `evalQuadBasis2D` over any cell `s` with
the same mesh widths `(d.dθ, d.dφ)` as `d`. -/
theorem gauss2x2_evalQuadBasis2D (d s : CartesianCell2D)
    (hsθ : s.dθ = d.dθ) (hsφ : s.dφ = d.dφ) (c : Fin 6 → ℝ) :
    gauss2x2CellRule.applyOn s (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c) =
      c 0 + c 1 * (s.θc - d.θc) + c 2 * (s.φc - d.φc) +
        c 3 * (s.θc - d.θc) ^ 2 + c 4 * (s.φc - d.φc) ^ 2 +
        c 5 * (s.θc - d.θc) * (s.φc - d.φc) := by
  have hsq12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hs12_ne : Real.sqrt 12 ≠ 0 := by positivity
  rw [CellQuadRule.applyOn_def, Fin.sum_univ_four]
  simp only [gauss2x2CellRule_weights, gauss2x2CellRule_nodes_zero, gauss2x2CellRule_nodes_one,
    gauss2x2CellRule_nodes_two, gauss2x2CellRule_nodes_three, cellQuadPoint_def,
    evalQuadBasis2D_def, hsθ, hsφ, smul_eq_mul]
  field_simp [hs12_ne]
  ring_nf
  rw [hsq12]
  ring

private theorem stencil9_center_diff (d : CartesianCell2D) (k : Fin 9) :
    ((stencil9 d k).θc - d.θc, (stencil9 d k).φc - d.φc) =
      (match k with
       | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (-d.dθ, d.dφ) | ⟨2, _⟩ => (0, d.dφ)
       | ⟨3, _⟩ => (d.dθ, d.dφ) | ⟨4, _⟩ => (-d.dθ, 0) | ⟨5, _⟩ => (d.dθ, 0)
       | ⟨6, _⟩ => (-d.dθ, -d.dφ) | ⟨7, _⟩ => (0, -d.dφ) | ⟨8, _⟩ => (d.dθ, -d.dφ)) ∧
      (stencil9 d k).dθ = d.dθ ∧ (stencil9 d k).dφ = d.dφ := by
  fin_cases k
  · exact ⟨by change (d.θc - d.θc, d.φc - d.φc) = _; ext <;> ring, rfl, rfl⟩
  · exact ⟨by change ((d.θc - d.dθ) - d.θc, (d.φc + d.dφ) - d.φc) = _; ext <;> ring, rfl, rfl⟩
  · exact ⟨by change (d.θc - d.θc, (d.φc + d.dφ) - d.φc) = _; ext <;> ring, rfl, rfl⟩
  · exact ⟨by change ((d.θc + d.dθ) - d.θc, (d.φc + d.dφ) - d.φc) = _; ext <;> ring, rfl, rfl⟩
  · exact ⟨by change ((d.θc - d.dθ) - d.θc, d.φc - d.φc) = _; ext <;> ring, rfl, rfl⟩
  · exact ⟨by change ((d.θc + d.dθ) - d.θc, d.φc - d.φc) = _; ext <;> ring, rfl, rfl⟩
  · exact ⟨by change ((d.θc - d.dθ) - d.θc, (d.φc - d.dφ) - d.φc) = _; ext <;> ring, rfl, rfl⟩
  · exact ⟨by change (d.θc - d.θc, (d.φc - d.dφ) - d.φc) = _; ext <;> ring, rfl, rfl⟩
  · exact ⟨by change ((d.θc + d.dθ) - d.θc, (d.φc - d.dφ) - d.φc) = _; ext <;> ring, rfl, rfl⟩

/-- `cwenoOptCoeffs2D` recovers the exact zero-mean $\mathbb{P}_2$ coefficients `c` from the
$2 \times 2$ Gauss cell averages of `evalQuadBasis2D ... c` over `stencil9 d`. -/
theorem cwenoOptCoeffs2D_gauss2x2_evalQuadBasis2D (d : CartesianCell2D) (c : Fin 6 → ℝ) :
    cwenoOptCoeffs2D d.dθ d.dφ
      (fun k ↦ gauss2x2CellRule.applyOn (stencil9 d k)
        (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c)) = c := by
  have hdθ : d.dθ ≠ 0 := d.hdθ.ne'
  have hdφ : d.dφ ≠ 0 := d.hdφ.ne'
  have hst : ∀ k : Fin 9,
      gauss2x2CellRule.applyOn (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c) =
        c 0 + c 1 * ((stencil9 d k).θc - d.θc) + c 2 * ((stencil9 d k).φc - d.φc) +
          c 3 * ((stencil9 d k).θc - d.θc) ^ 2 + c 4 * ((stencil9 d k).φc - d.φc) ^ 2 +
          c 5 * ((stencil9 d k).θc - d.θc) * ((stencil9 d k).φc - d.φc) := fun k ↦ by
    obtain ⟨_, hθ, hφ⟩ := stencil9_center_diff d k
    exact gauss2x2_evalQuadBasis2D d (stencil9 d k) hθ hφ c
  have hk0 : (stencil9 d 0).θc - d.θc = 0 ∧ (stencil9 d 0).φc - d.φc = 0 :=
    Prod.ext_iff.mp (stencil9_center_diff d 0).1
  have hk1 : (stencil9 d 1).θc - d.θc = -d.dθ ∧ (stencil9 d 1).φc - d.φc = d.dφ :=
    Prod.ext_iff.mp (stencil9_center_diff d 1).1
  have hk2 : (stencil9 d 2).θc - d.θc = 0 ∧ (stencil9 d 2).φc - d.φc = d.dφ :=
    Prod.ext_iff.mp (stencil9_center_diff d 2).1
  have hk3 : (stencil9 d 3).θc - d.θc = d.dθ ∧ (stencil9 d 3).φc - d.φc = d.dφ :=
    Prod.ext_iff.mp (stencil9_center_diff d 3).1
  have hk4 : (stencil9 d 4).θc - d.θc = -d.dθ ∧ (stencil9 d 4).φc - d.φc = 0 :=
    Prod.ext_iff.mp (stencil9_center_diff d 4).1
  have hk5 : (stencil9 d 5).θc - d.θc = d.dθ ∧ (stencil9 d 5).φc - d.φc = 0 :=
    Prod.ext_iff.mp (stencil9_center_diff d 5).1
  have hk6 : (stencil9 d 6).θc - d.θc = -d.dθ ∧ (stencil9 d 6).φc - d.φc = -d.dφ :=
    Prod.ext_iff.mp (stencil9_center_diff d 6).1
  have hk7 : (stencil9 d 7).θc - d.θc = 0 ∧ (stencil9 d 7).φc - d.φc = -d.dφ :=
    Prod.ext_iff.mp (stencil9_center_diff d 7).1
  have hk8 : (stencil9 d 8).θc - d.θc = d.dθ ∧ (stencil9 d 8).φc - d.φc = -d.dφ :=
    Prod.ext_iff.mp (stencil9_center_diff d 8).1
  funext i; rw [cwenoOptCoeffs2D_def]
  simp only [hst, hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8]
  revert i
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_⟩
  · change _ = c 1; field_simp [hdθ]; ring
  · change _ = c 2; field_simp [hdφ]; ring
  · change _ = c 3; field_simp [hdθ]; ring
  · change _ = c 4; field_simp [hdφ]; ring
  · change _ = c 5; field_simp [hdθ, hdφ]; ring

theorem gauss2x2_applyOn_const (d : CartesianCell2D) (a : ℝ) :
    gauss2x2CellRule.applyOn d (fun _ ↦ a) = a := by
  rw [CellQuadRule.applyOn_def, Fin.sum_univ_four]
  simp only [gauss2x2CellRule_weights, smul_eq_mul]; ring

theorem gauss2x2_applyOn_add (d : CartesianCell2D) (f g : ℝ × ℝ → ℝ) :
    gauss2x2CellRule.applyOn d (fun x ↦ f x + g x) =
      gauss2x2CellRule.applyOn d f + gauss2x2CellRule.applyOn d g := by
  rw [CellQuadRule.applyOn_def, CellQuadRule.applyOn_def, CellQuadRule.applyOn_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [smul_eq_mul]; ring

theorem gauss2x2_applyOn_sub (d : CartesianCell2D) (f g : ℝ × ℝ → ℝ) :
    gauss2x2CellRule.applyOn d (fun x ↦ f x - g x) =
      gauss2x2CellRule.applyOn d f - gauss2x2CellRule.applyOn d g := by
  rw [CellQuadRule.applyOn_def, CellQuadRule.applyOn_def, CellQuadRule.applyOn_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [smul_eq_mul]; ring

theorem gauss2x2_applyOn_const_mul (d : CartesianCell2D) (a : ℝ) (f : ℝ × ℝ → ℝ) :
    gauss2x2CellRule.applyOn d (fun x ↦ a * f x) = a * gauss2x2CellRule.applyOn d f := by
  rw [CellQuadRule.applyOn_def, CellQuadRule.applyOn_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [smul_eq_mul]; ring

theorem abs_gauss2x2_applyOn_le (d : CartesianCell2D) (f : ℝ × ℝ → ℝ) {M : ℝ}
    (hf : ∀ l : Fin 4, |f (cellQuadPoint d gauss2x2CellRule l)| ≤ M) :
    |gauss2x2CellRule.applyOn d f| ≤ M := by
  rw [CellQuadRule.applyOn_def]
  calc |∑ l : Fin 4, gauss2x2CellRule.weights l • f (cellQuadPoint d gauss2x2CellRule l)|
      ≤ ∑ l : Fin 4, |gauss2x2CellRule.weights l • f (cellQuadPoint d gauss2x2CellRule l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin 4, (1 / 4 : ℝ) * M := Finset.sum_le_sum fun l _ ↦ by
        rw [gauss2x2CellRule_weights, smul_eq_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact mul_le_mul_of_nonneg_left (hf l) (by norm_num)
    _ = M := by simp

theorem gauss2x2_cellQuadPoint_mem_Icc (d : CartesianCell2D) (l : Fin 4) :
    |((cellQuadPoint d gauss2x2CellRule l).1 - d.θc)| ≤ d.dθ / 2 ∧
      |((cellQuadPoint d gauss2x2CellRule l).2 - d.φc)| ≤ d.dφ / 2 := by
  have h12 : (1 : ℝ) / Real.sqrt 12 ≤ 1 / 2 := by
    have hs : (2 : ℝ) ≤ Real.sqrt 12 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have hp : (0 : ℝ) ≤ 1 / Real.sqrt 12 := by positivity
  rw [cellQuadPoint_def, add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul,
    abs_of_pos d.hdθ, abs_of_pos d.hdφ]
  have hnode : ∀ l : Fin 4,
      |(gauss2x2CellRule.nodes l).1| ≤ 1 / 2 ∧ |(gauss2x2CellRule.nodes l).2| ≤ 1 / 2 := by
    intro l; fin_cases l
    · change |(gauss2x2CellRule.nodes 0).1| ≤ 1 / 2 ∧ |(gauss2x2CellRule.nodes 0).2| ≤ 1 / 2
      rw [gauss2x2CellRule_nodes_zero]; simp only [abs_neg, abs_of_nonneg hp]; exact ⟨h12, h12⟩
    · change |(gauss2x2CellRule.nodes 1).1| ≤ 1 / 2 ∧ |(gauss2x2CellRule.nodes 1).2| ≤ 1 / 2
      rw [gauss2x2CellRule_nodes_one]; simp only [abs_neg, abs_of_nonneg hp]; exact ⟨h12, h12⟩
    · change |(gauss2x2CellRule.nodes 2).1| ≤ 1 / 2 ∧ |(gauss2x2CellRule.nodes 2).2| ≤ 1 / 2
      rw [gauss2x2CellRule_nodes_two]; simp only [abs_neg, abs_of_nonneg hp]; exact ⟨h12, h12⟩
    · change |(gauss2x2CellRule.nodes 3).1| ≤ 1 / 2 ∧ |(gauss2x2CellRule.nodes 3).2| ≤ 1 / 2
      rw [gauss2x2CellRule_nodes_three]; simp only [abs_of_nonneg hp]; exact ⟨h12, h12⟩
  exact ⟨mul_le_mul_of_nonneg_right (hnode l).1 d.hdθ.le |>.trans_eq (by ring),
    mul_le_mul_of_nonneg_right (hnode l).2 d.hdφ.le |>.trans_eq (by ring)⟩

/-! ### 2. Shifting Zero-Mean $\mathbb{P}_2$ Coefficients Across Cells -/

/-- Re-center zero-mean $\mathbb{P}_2$ coefficients `c` from $(\theta_i, \varphi_i)$ to
$(\theta_i + \delta\theta, \varphi_i + \delta\varphi)$ while keeping `(dθ, dφ)` fixed. -/
@[expose] noncomputable def shiftQuadCoeffs2D (δθ δφ : ℝ) (c : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![c 0 + c 1 * δθ + c 2 * δφ + c 3 * δθ ^ 2 + c 4 * δφ ^ 2 + c 5 * δθ * δφ,
    c 1 + 2 * c 3 * δθ + c 5 * δφ,
    c 2 + 2 * c 4 * δφ + c 5 * δθ,
    c 3, c 4, c 5]

theorem shiftQuadCoeffs2D_def (δθ δφ : ℝ) (c : Fin 6 → ℝ) :
    shiftQuadCoeffs2D δθ δφ c =
      ![c 0 + c 1 * δθ + c 2 * δφ + c 3 * δθ ^ 2 + c 4 * δφ ^ 2 + c 5 * δθ * δφ,
        c 1 + 2 * c 3 * δθ + c 5 * δφ,
        c 2 + 2 * c 4 * δφ + c 5 * δθ,
        c 3, c 4, c 5] := rfl

@[simp] theorem evalQuadBasis2D_shiftQuadCoeffs2D (θi φi dθ dφ δθ δφ : ℝ) (c : Fin 6 → ℝ)
    (x : ℝ × ℝ) :
    evalQuadBasis2D (θi + δθ) (φi + δφ) dθ dφ (shiftQuadCoeffs2D δθ δφ c) x =
      evalQuadBasis2D θi φi dθ dφ c x := by
  simp only [evalQuadBasis2D_def, shiftQuadCoeffs2D_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem isDivFreeCoeffs3_shiftQuadCoeffs2D {u v : Fin 6 → ℝ} (h : IsDivFreeCoeffs3 u v)
    (δθ δφ : ℝ) :
    IsDivFreeCoeffs3 (shiftQuadCoeffs2D δθ δφ u) (shiftQuadCoeffs2D δθ δφ v) := by
  rw [isDivFreeCoeffs3_iff] at h ⊢
  rcases h with ⟨hv2, hv4, hv5⟩
  have hs2 : shiftQuadCoeffs2D δθ δφ v 2 = v 2 + 2 * v 4 * δφ + v 5 * δθ := rfl
  have hs4 : shiftQuadCoeffs2D δθ δφ v 4 = v 4 := rfl
  have hs5 : shiftQuadCoeffs2D δθ δφ v 5 = v 5 := rfl
  have hu1 : shiftQuadCoeffs2D δθ δφ u 1 = u 1 + 2 * u 3 * δθ + u 5 * δφ := rfl
  have hu3 : shiftQuadCoeffs2D δθ δφ u 3 = u 3 := rfl
  have hu5 : shiftQuadCoeffs2D δθ δφ u 5 = u 5 := rfl
  rw [hs2, hs4, hs5, hu1, hu3, hu5, hv2, hv4, hv5]
  exact ⟨by ring, by ring, by ring⟩

/-! ### 3. Bivariate Smoothness Indicator and CWENO-Z Error Bounds -/

private theorem pderiv_X0_sub (θi : ℝ) :
    MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 0 - MvPolynomial.C θi) = 1 := by
  simp

private theorem pderiv_X1_sub_0 (φi : ℝ) :
    MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 - MvPolynomial.C φi) = 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [MvPolynomial.pderiv_X_of_ne h10]

private theorem pderiv_X0_sub_1 (θi : ℝ) :
    MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 - MvPolynomial.C θi) = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp [MvPolynomial.pderiv_X_of_ne h01]

private theorem pderiv_X1_sub_1 (φi : ℝ) :
    MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 1 - MvPolynomial.C φi) = 1 := by
  simp

private lemma quadMvPoly_partials (θi φi dθ dφ : ℝ) (c : Fin 6 → ℝ) :
    mvPolyPartial 1 0 (quadMvPoly θi φi dθ dφ c) =
      MvPolynomial.C (c 1) +
        MvPolynomial.C (2 * c 3) * (MvPolynomial.X 0 - MvPolynomial.C θi) +
        MvPolynomial.C (c 5) * (MvPolynomial.X 1 - MvPolynomial.C φi) ∧
    mvPolyPartial 0 1 (quadMvPoly θi φi dθ dφ c) =
      MvPolynomial.C (c 2) +
        MvPolynomial.C (2 * c 4) * (MvPolynomial.X 1 - MvPolynomial.C φi) +
        MvPolynomial.C (c 5) * (MvPolynomial.X 0 - MvPolynomial.C θi) ∧
    mvPolyPartial 2 0 (quadMvPoly θi φi dθ dφ c) = MvPolynomial.C (2 * c 3) ∧
    mvPolyPartial 0 2 (quadMvPoly θi φi dθ dφ c) = MvPolynomial.C (2 * c 4) ∧
    mvPolyPartial 1 1 (quadMvPoly θi φi dθ dφ c) = MvPolynomial.C (c 5) := by
  have h10_sq0 : MvPolynomial.pderiv (0 : Fin 2)
      ((MvPolynomial.X 0 - MvPolynomial.C θi) ^ 2 - MvPolynomial.C (dθ ^ 2 / 12)) =
      2 * (MvPolynomial.X 0 - MvPolynomial.C θi) := by
    simp [pow_two, pderiv_X0_sub]; ring
  have h10_sq1 : MvPolynomial.pderiv (0 : Fin 2)
      ((MvPolynomial.X 1 - MvPolynomial.C φi) ^ 2 - MvPolynomial.C (dφ ^ 2 / 12)) = 0 := by
    simp [pow_two, pderiv_X1_sub_0]
  have h01_sq0 : MvPolynomial.pderiv (1 : Fin 2)
      ((MvPolynomial.X 0 - MvPolynomial.C θi) ^ 2 - MvPolynomial.C (dθ ^ 2 / 12)) = 0 := by
    simp [pow_two, pderiv_X0_sub_1]
  have h01_sq1 : MvPolynomial.pderiv (1 : Fin 2)
      ((MvPolynomial.X 1 - MvPolynomial.C φi) ^ 2 - MvPolynomial.C (dφ ^ 2 / 12)) =
      2 * (MvPolynomial.X 1 - MvPolynomial.C φi) := by
    simp [pow_two, pderiv_X1_sub_1]; ring
  have h10_prod : MvPolynomial.pderiv (0 : Fin 2)
      ((MvPolynomial.X 0 - MvPolynomial.C θi) * (MvPolynomial.X 1 - MvPolynomial.C φi)) =
      MvPolynomial.X 1 - MvPolynomial.C φi := by
    rw [MvPolynomial.pderiv_mul, pderiv_X0_sub, pderiv_X1_sub_0]; ring
  have h01_prod : MvPolynomial.pderiv (1 : Fin 2)
      ((MvPolynomial.X 0 - MvPolynomial.C θi) * (MvPolynomial.X 1 - MvPolynomial.C φi)) =
      MvPolynomial.X 0 - MvPolynomial.C θi := by
    rw [MvPolynomial.pderiv_mul, pderiv_X0_sub_1, pderiv_X1_sub_1]; ring
  have h10 : mvPolyPartial 1 0 (quadMvPoly θi φi dθ dφ c) =
      MvPolynomial.C (c 1) +
        MvPolynomial.C (2 * c 3) * (MvPolynomial.X 0 - MvPolynomial.C θi) +
        MvPolynomial.C (c 5) * (MvPolynomial.X 1 - MvPolynomial.C φi) := by
    rw [mvPolyPartial_def, quadMvPoly_def]
    simp only [Fin.isValue, iterate_map_add, Function.iterate_zero, id_eq, Function.iterate_one,
      MvPolynomial.derivation_C, Derivation.leibniz, pderiv_X0_sub, smul_eq_mul, mul_one,
      mul_zero, add_zero, zero_add, pderiv_X1_sub_0, h10_sq0, h10_sq1, h10_prod,
      MvPolynomial.C_mul, add_left_inj, add_right_inj]
    rw [map_ofNat]; ring
  have h01 : mvPolyPartial 0 1 (quadMvPoly θi φi dθ dφ c) =
      MvPolynomial.C (c 2) +
        MvPolynomial.C (2 * c 4) * (MvPolynomial.X 1 - MvPolynomial.C φi) +
        MvPolynomial.C (c 5) * (MvPolynomial.X 0 - MvPolynomial.C θi) := by
    rw [mvPolyPartial_def, quadMvPoly_def]
    simp only [Fin.isValue, Function.iterate_one, MvPolynomial.derivation_C,
      Derivation.leibniz, pderiv_X0_sub_1, smul_eq_mul, mul_zero, add_zero, pderiv_X1_sub_1,
      mul_one, zero_add, h01_sq0, h01_sq1, h01_prod, iterate_map_add, Function.iterate_zero,
      id_eq, MvPolynomial.C_mul, add_left_inj, add_right_inj]
    rw [map_ofNat]; ring
  have h20 : mvPolyPartial 2 0 (quadMvPoly θi φi dθ dφ c) = MvPolynomial.C (2 * c 3) := by
    change MvPolynomial.pderiv (0 : Fin 2) (mvPolyPartial 1 0 (quadMvPoly θi φi dθ dφ c)) = _
    rw [h10]
    simp [pderiv_X0_sub, pderiv_X1_sub_0]
  have h02 : mvPolyPartial 0 2 (quadMvPoly θi φi dθ dφ c) = MvPolynomial.C (2 * c 4) := by
    change MvPolynomial.pderiv (1 : Fin 2) (mvPolyPartial 0 1 (quadMvPoly θi φi dθ dφ c)) = _
    rw [h01]
    simp [pderiv_X1_sub_1, pderiv_X0_sub_1]
  have h11 : mvPolyPartial 1 1 (quadMvPoly θi φi dθ dφ c) = MvPolynomial.C (c 5) := by
    change MvPolynomial.pderiv (0 : Fin 2) (mvPolyPartial 0 1 (quadMvPoly θi φi dθ dφ c)) = _
    rw [h01]
    simp [pderiv_X1_sub_0, pderiv_X0_sub]
  exact ⟨h10, h01, h20, h02, h11⟩

private lemma continuous_mvPolyEval (p : MvPolynomial (Fin 2) ℝ) :
    Continuous fun x ↦ MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq =>
    simp only [map_add]; exact Continuous.add hp hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]; exact Continuous.mul hp (continuous_apply i)

/-- Upper bound on the bivariate smoothness indicator of `quadMvPoly` over `[θi ± dθ/2] ×
[φi ± dφ/2]` when `0 < dθ ≤ 1`, `0 < dφ ≤ 1`, and `∀ j, |c j| ≤ M`. -/
theorem bivSmoothnessIndicator_quadMvPoly_le (θi φi dθ dφ M : ℝ)
    (hdθ : 0 < dθ) (hdφ : 0 < dφ) (hdθ1 : dθ ≤ 1) (hdφ1 : dφ ≤ 1) (hM : 0 ≤ M)
    (c : Fin 6 → ℝ) (hc : ∀ j : Fin 6, |c j| ≤ M) :
    let V : Set (Fin 2 → ℝ) :=
      Set.univ.pi ![Set.Icc (θi - dθ / 2) (θi + dθ / 2), Set.Icc (φi - dφ / 2) (φi + dφ / 2)]
    bivSmoothnessIndicator 2 V (quadMvPoly θi φi dθ dφ c) ≤ 45 * M ^ 2 * (dθ * dφ) := by
  intro V
  have hvol_eq : volume V = ENNReal.ofReal (dθ * dφ) := by
    dsimp only [V]; rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
    rw [show θi + dθ / 2 - (θi - dθ / 2) = dθ by ring,
      show φi + dφ / 2 - (φi - dφ / 2) = dφ by ring, ← ENNReal.ofReal_mul hdθ.le]
  have hvol_real : (volume V).toReal = dθ * dφ := by
    rw [hvol_eq, ENNReal.toReal_ofReal (mul_nonneg hdθ.le hdφ.le)]
  have hcomp : IsCompact V :=
    isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  obtain ⟨h10, h01, h20, h02, h11⟩ := quadMvPoly_partials θi φi dθ dφ c
  have hmem_x (x : Fin 2 → ℝ) (hx : x ∈ V) :
      |x 0 - θi| ≤ 1 / 2 ∧ |x 1 - φi| ≤ 1 / 2 := by
    have h0 := hx (0 : Fin 2) (Set.mem_univ _)
    have h1 := hx (1 : Fin 2) (Set.mem_univ _)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc] at h0 h1
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hint_bnd (p : MvPolynomial (Fin 2) ℝ)
      (hp : ∀ x ∈ V, |MvPolynomial.eval x p| ≤ 3 * M) :
      ∫ x in V, (MvPolynomial.eval x p) ^ 2 ≤ (3 * M) ^ 2 * (dθ * dφ) := by
    have hcont1 : Continuous fun x : Fin 2 → ℝ ↦ (MvPolynomial.eval x p) ^ 2 :=
      (continuous_mvPolyEval p).pow 2
    have hi1 : IntegrableOn (fun x : Fin 2 → ℝ ↦ (MvPolynomial.eval x p) ^ 2) V :=
      hcont1.continuousOn.integrableOn_compact hcomp
    have hi2 : IntegrableOn (fun _ : Fin 2 → ℝ ↦ (3 * M) ^ 2) V :=
      continuous_const.continuousOn.integrableOn_compact hcomp
    calc ∫ x in V, (MvPolynomial.eval x p) ^ 2
        ≤ ∫ _x in V, (3 * M) ^ 2 := by
          refine setIntegral_mono_on hi1 hi2 hcomp.measurableSet fun x hx ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hp x hx) 2
      _ = (3 * M) ^ 2 * (dθ * dφ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_real, mul_comm]
  have hb10 : ∫ x in V, (MvPolynomial.eval x (mvPolyPartial 1 0 (quadMvPoly θi φi dθ dφ c))) ^ 2 ≤
      (3 * M) ^ 2 * (dθ * dφ) := hint_bnd _ fun x hx ↦ by
    obtain ⟨hx0, hx1⟩ := hmem_x x hx
    rw [h10]; simp only [map_add, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    calc |c 1 + 2 * c 3 * (x 0 - θi) + c 5 * (x 1 - φi)|
        ≤ |c 1 + 2 * c 3 * (x 0 - θi)| + |c 5 * (x 1 - φi)| := abs_add_le _ _
      _ ≤ (|c 1| + |2 * c 3 * (x 0 - θi)|) + |c 5 * (x 1 - φi)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |c 1| + 2 * |c 3| * |x 0 - θi| + |c 5| * |x 1 - φi| := by
          simp only [abs_mul, Nat.abs_ofNat, mul_assoc]
      _ ≤ M + 2 * M * (1 / 2) + M * (1 / 2) := by gcongr; exacts [hc 1, hc 3, hc 5]
      _ ≤ 3 * M := by linarith
  have hb01 : ∫ x in V, (MvPolynomial.eval x (mvPolyPartial 0 1 (quadMvPoly θi φi dθ dφ c))) ^ 2 ≤
      (3 * M) ^ 2 * (dθ * dφ) := hint_bnd _ fun x hx ↦ by
    obtain ⟨hx0, hx1⟩ := hmem_x x hx
    rw [h01]; simp only [map_add, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    calc |c 2 + 2 * c 4 * (x 1 - φi) + c 5 * (x 0 - θi)|
        ≤ |c 2 + 2 * c 4 * (x 1 - φi)| + |c 5 * (x 0 - θi)| := abs_add_le _ _
      _ ≤ (|c 2| + |2 * c 4 * (x 1 - φi)|) + |c 5 * (x 0 - θi)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |c 2| + 2 * |c 4| * |x 1 - φi| + |c 5| * |x 0 - θi| := by
          simp only [abs_mul, Nat.abs_ofNat, mul_assoc]
      _ ≤ M + 2 * M * (1 / 2) + M * (1 / 2) := by gcongr; exacts [hc 2, hc 4, hc 5]
      _ ≤ 3 * M := by linarith
  have hb20 : ∫ x in V, (MvPolynomial.eval x (mvPolyPartial 2 0 (quadMvPoly θi φi dθ dφ c))) ^ 2 ≤
      (3 * M) ^ 2 * (dθ * dφ) := hint_bnd _ fun _ _ ↦ by
    rw [h20, MvPolynomial.eval_C, abs_mul, Nat.abs_ofNat]; linarith [hc 3]
  have hb02 : ∫ x in V, (MvPolynomial.eval x (mvPolyPartial 0 2 (quadMvPoly θi φi dθ dφ c))) ^ 2 ≤
      (3 * M) ^ 2 * (dθ * dφ) := hint_bnd _ fun _ _ ↦ by
    rw [h02, MvPolynomial.eval_C, abs_mul, Nat.abs_ofNat]; linarith [hc 4]
  have hb11 : ∫ x in V, (MvPolynomial.eval x (mvPolyPartial 1 1 (quadMvPoly θi φi dθ dφ c))) ^ 2 ≤
      (3 * M) ^ 2 * (dθ * dφ) := hint_bnd _ fun _ _ ↦ by
    rw [h11, MvPolynomial.eval_C]; linarith [hc 5]
  have hf_eq : ((Finset.range 3 ×ˢ Finset.range 3).filter
      (fun ab ↦ 1 ≤ ab.1 + ab.2 ∧ ab.1 + ab.2 ≤ 2) : Finset (ℕ × ℕ)) =
      {(1, 0), (0, 1), (2, 0), (0, 2), (1, 1)} := by decide
  rw [bivSmoothnessIndicator_def, hf_eq, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  linarith

/-- Uniform smoothness-indicator and WENO-Z perturbation bound on `cwenoCoeffs2D` when all
optimal and directional basis coefficients are bounded by `M`. -/
theorem cwenoCoeffs2D_sub_opt_le (εWeno θi φi dθ dφ M : ℝ)
    (hε : 0 < εWeno) (hdθ : 0 < dθ) (hdφ : 0 < dφ) (hdθ1 : dθ ≤ 1) (hdφ1 : dφ ≤ 1)
    (hM : 0 ≤ M) (u : Fin 9 → ℝ)
    (hOpt : ∀ j : Fin 6, |cwenoOptCoeffs2D dθ dφ u j| ≤ M)
    (hDir : ∀ (m : Fin 4) (j : Fin 6), |cwenoDirCoeffs2D dθ dφ u m j| ≤ M) :
    let si := cwenoSmoothness2D θi φi dθ dφ u
    let τ := wenoZTau si
    (∀ k : Fin 5, si k ≤ 405 * M ^ 2 * (dθ * dφ)) ∧
      τ ≤ (405 * M ^ 2 * (dθ * dφ)) ^ 4 ∧
      ∀ j : Fin 6,
        |cwenoCoeffs2D εWeno τ θi φi dθ dφ u j - cwenoOptCoeffs2D dθ dφ u j| ≤
          (3 * M / εWeno) * (405 * M ^ 2 * (dθ * dφ)) ^ 4 := by
  intro si τ
  have hst_bnd : ∀ (k : Fin 5) (j : Fin 6),
      |cwenoStencils cwenoWeights2D (cwenoOptCoeffs2D dθ dφ u)
        (cwenoDirCoeffs2D dθ dφ u) k j| ≤ 3 * M := fun k j ↦ by
    refine Fin.cases ?_ (fun m ↦ (hDir m j).trans (by linarith)) k
    rw [cwenoStencils_zero, cwenoCentral_def]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.sum_univ_four, smul_eq_mul]
    have hw0 : cwenoWeights2D 0 = 1 / 2 := rfl
    have hw1 : cwenoWeights2D (Fin.succ 0) = 1 / 8 := rfl
    have hw2 : cwenoWeights2D (Fin.succ 1) = 1 / 8 := rfl
    have hw3 : cwenoWeights2D (Fin.succ 2) = 1 / 8 := rfl
    have hw4 : cwenoWeights2D (Fin.succ 3) = 1 / 8 := rfl
    rw [hw0, hw1, hw2, hw3, hw4]
    have ha : |(1 / 2 : ℝ)⁻¹ * (cwenoOptCoeffs2D dθ dφ u j -
        (1 / 8 * cwenoDirCoeffs2D dθ dφ u 0 j + 1 / 8 * cwenoDirCoeffs2D dθ dφ u 1 j +
          1 / 8 * cwenoDirCoeffs2D dθ dφ u 2 j + 1 / 8 * cwenoDirCoeffs2D dθ dφ u 3 j))| =
        2 * |cwenoOptCoeffs2D dθ dφ u j -
          (1 / 8 * cwenoDirCoeffs2D dθ dφ u 0 j + 1 / 8 * cwenoDirCoeffs2D dθ dφ u 1 j +
            1 / 8 * cwenoDirCoeffs2D dθ dφ u 2 j + 1 / 8 * cwenoDirCoeffs2D dθ dφ u 3 j)| := by
      rw [abs_mul]; norm_num
    rw [ha]
    have hsum : |1 / 8 * cwenoDirCoeffs2D dθ dφ u 0 j + 1 / 8 * cwenoDirCoeffs2D dθ dφ u 1 j +
        1 / 8 * cwenoDirCoeffs2D dθ dφ u 2 j + 1 / 8 * cwenoDirCoeffs2D dθ dφ u 3 j| ≤ M / 2 := by
      calc _ ≤ (1 / 8) * |cwenoDirCoeffs2D dθ dφ u 0 j| + (1 / 8) * |cwenoDirCoeffs2D dθ dφ u 1 j| +
            (1 / 8) * |cwenoDirCoeffs2D dθ dφ u 2 j| +
              (1 / 8) * |cwenoDirCoeffs2D dθ dφ u 3 j| := by
            have h1 := abs_add_le (1 / 8 * cwenoDirCoeffs2D dθ dφ u 0 j +
              1 / 8 * cwenoDirCoeffs2D dθ dφ u 1 j + 1 / 8 * cwenoDirCoeffs2D dθ dφ u 2 j)
              (1 / 8 * cwenoDirCoeffs2D dθ dφ u 3 j)
            have h2 := abs_add_le (1 / 8 * cwenoDirCoeffs2D dθ dφ u 0 j +
              1 / 8 * cwenoDirCoeffs2D dθ dφ u 1 j) (1 / 8 * cwenoDirCoeffs2D dθ dφ u 2 j)
            have h3 := abs_add_le (1 / 8 * cwenoDirCoeffs2D dθ dφ u 0 j)
              (1 / 8 * cwenoDirCoeffs2D dθ dφ u 1 j)
            simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h1 h2 h3
            linarith
        _ ≤ (1 / 8) * M + (1 / 8) * M + (1 / 8) * M + (1 / 8) * M := by
            gcongr; exacts [hDir 0 j, hDir 1 j, hDir 2 j, hDir 3 j]
        _ = M / 2 := by ring
    have hd : |cwenoOptCoeffs2D dθ dφ u j -
        (1 / 8 * cwenoDirCoeffs2D dθ dφ u 0 j + 1 / 8 * cwenoDirCoeffs2D dθ dφ u 1 j +
          1 / 8 * cwenoDirCoeffs2D dθ dφ u 2 j + 1 / 8 * cwenoDirCoeffs2D dθ dφ u 3 j)| ≤
        M + M / 2 := (abs_sub _ _).trans (add_le_add (hOpt j) hsum)
    linarith
  have hsi : ∀ k : Fin 5, si k ≤ 405 * M ^ 2 * (dθ * dφ) := fun k ↦ by
    dsimp only [si]; rw [cwenoSmoothness2D_def]
    exact (bivSmoothnessIndicator_quadMvPoly_le θi φi dθ dφ (3 * M) hdθ hdφ hdθ1 hdφ1
      (by positivity) _ (hst_bnd k)).trans_eq (by ring)
  have hτ_le : τ ≤ (405 * M ^ 2 * (dθ * dφ)) ^ 4 := by
    dsimp only [τ]; rw [wenoZTau_def]
    refine pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (by positivity)) ?_ 4
    have hb : ∀ m : Fin 4, |si m.succ - si 0| ≤ 405 * M ^ 2 * (dθ * dφ) := fun m ↦
      abs_sub_le_iff.mpr ⟨by linarith [hsi m.succ, cwenoSmoothness2D_nonneg θi φi dθ dφ u 0],
        by linarith [hsi 0, cwenoSmoothness2D_nonneg θi φi dθ dφ u m.succ]⟩
    calc (∑ m : Fin 4, |si m.succ - si 0|) / ((4 : ℕ) : ℝ)
        ≤ (∑ _m : Fin 4, (405 * M ^ 2 * (dθ * dφ))) / 4 :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ hb m) (by positivity)
      _ = 405 * M ^ 2 * (dθ * dφ) := by simp
  refine ⟨hsi, hτ_le, fun j ↦ ?_⟩
  rw [cwenoCoeffs2D_def]
  have hsub := congrFun (cwenoRecon_sub_pOpt (ε := εWeno) (τ := τ)
    (si := si) cwenoWeights2D_zero_ne (cwenoOptCoeffs2D dθ dφ u) (cwenoDirCoeffs2D dθ dφ u)) j
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsub
  rw [hsub]
  have hτ0 : 0 ≤ τ := wenoZTau_nonneg _
  have hw := fun k ↦ abs_wenoZWeight_sub_linear_le (ε := εWeno) (τ := τ)
    cwenoWeights2D_nonneg sum_cwenoWeights2D hτ0 hε (cwenoSmoothness2D_nonneg θi φi dθ dφ u) k
  calc |∑ k : Fin 5, (wenoZWeight εWeno τ cwenoWeights2D si k - cwenoWeights2D k) *
          cwenoStencils cwenoWeights2D (cwenoOptCoeffs2D dθ dφ u)
            (cwenoDirCoeffs2D dθ dφ u) k j|
      ≤ ∑ k : Fin 5, |wenoZWeight εWeno τ cwenoWeights2D si k - cwenoWeights2D k| *
          |cwenoStencils cwenoWeights2D (cwenoOptCoeffs2D dθ dφ u)
            (cwenoDirCoeffs2D dθ dφ u) k j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; rfl)
    _ ≤ ∑ k : Fin 5, (cwenoWeights2D k * (τ / εWeno)) * (3 * M) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul (hw k) (hst_bnd k j) (abs_nonneg _)
          (mul_nonneg (cwenoWeights2D_nonneg k) (div_nonneg hτ0 hε.le))
    _ = (∑ k : Fin 5, cwenoWeights2D k) * ((3 * M / εWeno) * τ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ 1 * ((3 * M / εWeno) * (405 * M ^ 2 * (dθ * dφ)) ^ 4) := by
        rw [sum_cwenoWeights2D]; gcongr
    _ = (3 * M / εWeno) * (405 * M ^ 2 * (dθ * dφ)) ^ 4 := one_mul _

private theorem deriv_evalQuadBasis2D_theta (θi φi dθ dφ : ℝ) (c : Fin 6 → ℝ) (θ φ : ℝ) :
    deriv (fun θ' ↦ evalQuadBasis2D θi φi dθ dφ c (θ', φ)) θ =
      c 1 + 2 * c 3 * (θ - θi) + c 5 * (φ - φi) := by
  set base : ℝ := c 0 + c 2 * (φ - φi) - c 3 * (dθ ^ 2 / 12) +
    c 4 * ((φ - φi) ^ 2 - dφ ^ 2 / 12)
  have hfun : (fun θ' ↦ evalQuadBasis2D θi φi dθ dφ c (θ', φ)) =
      fun θ' ↦ base + (c 1 + c 5 * (φ - φi)) * (θ' - θi) + c 3 * (θ' - θi) ^ 2 := by
    ext θ'; dsimp only [base]; rw [evalQuadBasis2D_def]; ring
  have hd1 : HasDerivAt (fun θ' ↦ θ' - θi) 1 θ := (hasDerivAt_id θ).sub_const θi
  have hd : HasDerivAt
      (fun θ' ↦ base + (c 1 + c 5 * (φ - φi)) * (θ' - θi) + c 3 * (θ' - θi) ^ 2)
      (0 + (c 1 + c 5 * (φ - φi)) * 1 + c 3 * (↑2 * (θ - θi) ^ (2 - 1) * 1)) θ :=
    ((hasDerivAt_const θ base).add (hd1.const_mul _)).add ((hd1.pow 2).const_mul (c 3))
  rw [hfun, hd.deriv]; ring

private theorem deriv_evalQuadBasis2D_phi (θi φi dθ dφ : ℝ) (c : Fin 6 → ℝ) (θ φ : ℝ) :
    deriv (fun φ' ↦ evalQuadBasis2D θi φi dθ dφ c (θ, φ')) φ =
      c 2 + 2 * c 4 * (φ - φi) + c 5 * (θ - θi) := by
  set base : ℝ := c 0 + c 1 * (θ - θi) + c 3 * ((θ - θi) ^ 2 - dθ ^ 2 / 12) -
    c 4 * (dφ ^ 2 / 12)
  have hfun : (fun φ' ↦ evalQuadBasis2D θi φi dθ dφ c (θ, φ')) =
      fun φ' ↦ base + (c 2 + c 5 * (θ - θi)) * (φ' - φi) + c 4 * (φ' - φi) ^ 2 := by
    ext φ'; dsimp only [base]; rw [evalQuadBasis2D_def]; ring
  have hd1 : HasDerivAt (fun φ' ↦ φ' - φi) 1 φ := (hasDerivAt_id φ).sub_const φi
  have hd : HasDerivAt
      (fun φ' ↦ base + (c 2 + c 5 * (θ - θi)) * (φ' - φi) + c 4 * (φ' - φi) ^ 2)
      (0 + (c 2 + c 5 * (θ - θi)) * 1 + c 4 * (↑2 * (φ - φi) ^ (2 - 1) * 1)) φ :=
    ((hasDerivAt_const φ base).add (hd1.const_mul _)).add ((hd1.pow 2).const_mul (c 4))
  rw [hfun, hd.deriv]; ring

private lemma cwenoDirCoeffs2D_abs_le (dθ dφ M : ℝ) (u : Fin 9 → ℝ)
    (h0 : |u 0| ≤ M) (h50 : |(u 5 - u 0) / dθ| ≤ M) (h04 : |(u 0 - u 4) / dθ| ≤ M)
    (h20 : |(u 2 - u 0) / dφ| ≤ M) (h07 : |(u 0 - u 7) / dφ| ≤ M)
    (m : Fin 4) (j : Fin 6) : |cwenoDirCoeffs2D dθ dφ u m j| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans h0
  have hZ : |(0 : ℝ)| ≤ M := by simpa only [abs_zero] using hM
  fin_cases m <;> rw [cwenoDirCoeffs2D_def] <;> fin_cases j <;> dsimp only <;>
    first | exact h0 | exact h50 | exact h04 | exact h20 | exact h07 | exact hZ

private lemma cwenoOptCoeffs2D_add (dθ dφ : ℝ) (a b : Fin 9 → ℝ) :
    cwenoOptCoeffs2D dθ dφ (a + b) = cwenoOptCoeffs2D dθ dφ a + cwenoOptCoeffs2D dθ dφ b := by
  funext i
  rw [Pi.add_apply, cwenoOptCoeffs2D_def, cwenoOptCoeffs2D_def, cwenoOptCoeffs2D_def]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_
    (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) i) i) i) i) i) i <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.add_apply]
  all_goals ring

private lemma cwenoOptCoeffs2D_err_le (d : CartesianCell2D) (r cLo B : ℝ)
    (hr : 0 < r) (hcLo : 0 < cLo) (hB : 0 ≤ B)
    (hθLo : cLo * r ≤ d.dθ) (hφLo : cLo * r ≤ d.dφ)
    (err : Fin 9 → ℝ) (herr : ∀ k : Fin 9, |err k| ≤ B * r ^ 3) :
    |cwenoOptCoeffs2D d.dθ d.dφ err 0| ≤ B * r ^ 3 ∧
      |cwenoOptCoeffs2D d.dθ d.dφ err 1| ≤ (B / cLo) * r ^ 2 ∧
      |cwenoOptCoeffs2D d.dθ d.dφ err 2| ≤ (B / cLo) * r ^ 2 ∧
      |cwenoOptCoeffs2D d.dθ d.dφ err 3| ≤ (2 * B / cLo ^ 2) * r ∧
      |cwenoOptCoeffs2D d.dθ d.dφ err 4| ≤ (2 * B / cLo ^ 2) * r ∧
      |cwenoOptCoeffs2D d.dθ d.dφ err 5| ≤ (2 * B / cLo ^ 2) * r := by
  have hdθ_pos : 0 < d.dθ := d.hdθ; have hdφ_pos : 0 < d.dφ := d.hdφ
  have hθInv : r / d.dθ ≤ 1 / cLo := by rw [div_le_div_iff₀ hdθ_pos hcLo]; linarith
  have hφInv : r / d.dφ ≤ 1 / cLo := by rw [div_le_div_iff₀ hdφ_pos hcLo]; linarith
  have hθ2Inv : r ^ 2 / d.dθ ^ 2 ≤ 1 / cLo ^ 2 := by
    calc r ^ 2 / d.dθ ^ 2 = (r / d.dθ) ^ 2 := by ring
      _ ≤ (1 / cLo) ^ 2 := pow_le_pow_left₀ (div_nonneg hr.le hdθ_pos.le) hθInv 2
      _ = 1 / cLo ^ 2 := by ring
  have hφ2Inv : r ^ 2 / d.dφ ^ 2 ≤ 1 / cLo ^ 2 := by
    calc r ^ 2 / d.dφ ^ 2 = (r / d.dφ) ^ 2 := by ring
      _ ≤ (1 / cLo) ^ 2 := pow_le_pow_left₀ (div_nonneg hr.le hdφ_pos.le) hφInv 2
      _ = 1 / cLo ^ 2 := by ring
  have hθφInv : r ^ 2 / (d.dθ * d.dφ) ≤ 1 / cLo ^ 2 := by
    rw [show r ^ 2 / (d.dθ * d.dφ) = (r / d.dθ) * (r / d.dφ) by ring,
      show 1 / cLo ^ 2 = (1 / cLo) * (1 / cLo) by ring]
    exact mul_le_mul hθInv hφInv (div_nonneg hr.le hdφ_pos.le) (by positivity)
  have h0 := herr 0; have h1 := herr 1; have h2 := herr 2; have h3 := herr 3
  have h4 := herr 4; have h5 := herr 5; have h6 := herr 6; have h7 := herr 7; have h8 := herr 8
  rw [cwenoOptCoeffs2D_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.cons_val_zero] using h0
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * d.dθ)]
    calc |err 5 - err 4| / (2 * d.dθ) ≤ (B * r ^ 3 + B * r ^ 3) / (2 * d.dθ) :=
          div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h5 h4)) (by positivity)
      _ = B * (r / d.dθ) * r ^ 2 := by ring
      _ ≤ B * (1 / cLo) * r ^ 2 := by gcongr
      _ = (B / cLo) * r ^ 2 := by ring
  · simp only [Matrix.cons_val]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * d.dφ)]
    calc |err 2 - err 7| / (2 * d.dφ) ≤ (B * r ^ 3 + B * r ^ 3) / (2 * d.dφ) :=
          div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h2 h7)) (by positivity)
      _ = B * (r / d.dφ) * r ^ 2 := by ring
      _ ≤ B * (1 / cLo) * r ^ 2 := by gcongr
      _ = (B / cLo) * r ^ 2 := by ring
  · simp only [Matrix.cons_val]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * d.dθ ^ 2)]
    have hn : |err 5 - 2 * err 0 + err 4| ≤ 4 * (B * r ^ 3) := by
      have ha := abs_add_le (err 5 - 2 * err 0) (err 4)
      have hb := abs_sub (err 5) (2 * err 0)
      rw [abs_mul, Nat.abs_ofNat] at hb; linarith
    calc |err 5 - 2 * err 0 + err 4| / (2 * d.dθ ^ 2)
        ≤ (4 * (B * r ^ 3)) / (2 * d.dθ ^ 2) := div_le_div_of_nonneg_right hn (by positivity)
      _ = 2 * B * (r ^ 2 / d.dθ ^ 2) * r := by ring
      _ ≤ 2 * B * (1 / cLo ^ 2) * r := by gcongr
      _ = (2 * B / cLo ^ 2) * r := by ring
  · simp only [Matrix.cons_val]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * d.dφ ^ 2)]
    have hn : |err 2 - 2 * err 0 + err 7| ≤ 4 * (B * r ^ 3) := by
      have ha := abs_add_le (err 2 - 2 * err 0) (err 7)
      have hb := abs_sub (err 2) (2 * err 0)
      rw [abs_mul, Nat.abs_ofNat] at hb; linarith
    calc |err 2 - 2 * err 0 + err 7| / (2 * d.dφ ^ 2)
        ≤ (4 * (B * r ^ 3)) / (2 * d.dφ ^ 2) := div_le_div_of_nonneg_right hn (by positivity)
      _ = 2 * B * (r ^ 2 / d.dφ ^ 2) * r := by ring
      _ ≤ 2 * B * (1 / cLo ^ 2) * r := by gcongr
      _ = (2 * B / cLo ^ 2) * r := by ring
  · simp only [Matrix.cons_val]
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * d.dθ * d.dφ)]
    have hn : |err 3 - err 1 - err 8 + err 6| ≤ 4 * (B * r ^ 3) := by
      have ha := abs_add_le (err 3 - err 1 - err 8) (err 6)
      have hb := abs_sub (err 3 - err 1) (err 8)
      have hc := abs_sub (err 3) (err 1)
      linarith
    calc |err 3 - err 1 - err 8 + err 6| / (4 * d.dθ * d.dφ)
        ≤ (4 * (B * r ^ 3)) / (4 * d.dθ * d.dφ) := div_le_div_of_nonneg_right hn (by positivity)
      _ = B * (r ^ 2 / (d.dθ * d.dφ)) * r := by ring
      _ ≤ B * (1 / cLo ^ 2) * r := by gcongr
      _ ≤ (2 * B / cLo ^ 2) * r := by
          linarith [show 0 ≤ (B / cLo ^ 2) * r by positivity,
            show B * (1 / cLo ^ 2) * r = (B / cLo ^ 2) * r by ring,
            show (2 * B / cLo ^ 2) * r = 2 * ((B / cLo ^ 2) * r) by ring]

private lemma cwenoRecon2D_of_quad_plus_err_aux
    (εWeno cLo C0p M0 B M_dir M_opt M_tot Cw K0 K1 K2 Kv Kd : ℝ)
    (hε : 0 < εWeno) (hcLo : 0 < cLo) (hC0p : 0 ≤ C0p) (hM0 : 0 ≤ M0) (hB : 0 ≤ B)
    (hMtot0 : 0 ≤ M_tot) (hCw0 : 0 ≤ Cw) (hK1_0 : 0 ≤ K1) (hK2_0 : 0 ≤ K2)
    (hMdir_eq : M0 + M0 * C0p + B + 2 * B / cLo ≤ M_dir)
    (hMopt_eq : M0 + B + B / cLo + 2 * B / cLo ^ 2 ≤ M_opt)
    (hMtot_dir : M_dir ≤ M_tot) (hMtot_opt : M_opt ≤ M_tot)
    (hCw_eq : (3 * M_tot / εWeno) * (405 * M_tot ^ 2 * C0p ^ 2) ^ 4 = Cw)
    (hK0_eq : B + Cw = K0) (hK1_eq : B / cLo + Cw = K1) (hK2_eq : 2 * B / cLo ^ 2 + Cw = K2)
    (hKv_eq : K0 + 4 * C0p * K1 + 12 * C0p ^ 2 * K2 = Kv)
    (hKd_eq : K1 + 6 * C0p * K2 = Kd)
    (d : CartesianCell2D) (r : ℝ) (c0 : Fin 6 → ℝ) (err : Fin 9 → ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hdθ1 : d.dθ ≤ 1) (hdφ1 : d.dφ ≤ 1)
    (hθLo : cLo * r ≤ d.dθ) (hθHi : d.dθ ≤ C0p * r) (hφLo : cLo * r ≤ d.dφ) (hφHi : d.dφ ≤ C0p * r)
    (hc0 : ∀ j : Fin 6, |c0 j| ≤ M0) (herr : ∀ k : Fin 9, |err k| ≤ B * r ^ 3) :
    let u : Fin 9 → ℝ := fun k ↦
      gauss2x2CellRule.applyOn (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0) + err k
    let τ := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ u)
    let cHat := cwenoCoeffs2D εWeno τ d.θc d.φc d.dθ d.dφ u
    (|(cHat - c0) 0| ≤ K0 * r ^ 3 ∧
     |(cHat - c0) 1| ≤ K1 * r ^ 2 ∧ |(cHat - c0) 2| ≤ K1 * r ^ 2 ∧
     |(cHat - c0) 3| ≤ K2 * r ∧ |(cHat - c0) 4| ≤ K2 * r ∧ |(cHat - c0) 5| ≤ K2 * r) ∧
    ∀ x : ℝ × ℝ, |x.1 - d.θc| ≤ 2 * d.dθ → |x.2 - d.φc| ≤ 2 * d.dφ →
      |cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ x u -
          evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 x| ≤ Kv * r ^ 3 ∧
      |deriv (fun θ' ↦ cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ (θ', x.2) u) x.1 -
          deriv (fun θ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 (θ', x.2)) x.1| ≤
        Kd * r ^ 2 ∧
      |deriv (fun φ' ↦ cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ (x.1, φ') u) x.2 -
          deriv (fun φ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 (x.1, φ')) x.2| ≤
        Kd * r ^ 2 := by
  intro u τ cHat
  have hdθ_pos : 0 < d.dθ := d.hdθ; have hdφ_pos : 0 < d.dφ := d.hdφ
  have hr2_le1 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
  have hr3_le1 : r ^ 3 ≤ 1 := pow_le_one₀ hr.le hr1
  have hr3_le2 : r ^ 3 ≤ r ^ 2 := by
    calc r ^ 3 = r ^ 2 * r := by ring
      _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)
      _ = r ^ 2 := mul_one _
  have hr3_le1' : r ^ 3 ≤ r := by
    calc r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr2_le1 hr.le
      _ = r := mul_one _
  have hθInv : r / d.dθ ≤ 1 / cLo := by rw [div_le_div_iff₀ hdθ_pos hcLo]; linarith
  have hφInv : r / d.dφ ≤ 1 / cLo := by rw [div_le_div_iff₀ hdφ_pos hcLo]; linarith
  set avgQ : Fin 9 → ℝ :=
    fun k ↦ gauss2x2CellRule.applyOn (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0)
  have hu_eq : u = avgQ + err := rfl
  have hOptQ : cwenoOptCoeffs2D d.dθ d.dφ avgQ = c0 :=
    cwenoOptCoeffs2D_gauss2x2_evalQuadBasis2D d c0
  have hOpt_lin : cwenoOptCoeffs2D d.dθ d.dφ u = c0 + cwenoOptCoeffs2D d.dθ d.dφ err := by
    rw [hu_eq, cwenoOptCoeffs2D_add, hOptQ]
  obtain ⟨he0, he1, he2, he3, he4, he5⟩ :=
    cwenoOptCoeffs2D_err_le d r cLo B hr hcLo hB hθLo hφLo err herr
  have hOpt_tot : ∀ j : Fin 6, |cwenoOptCoeffs2D d.dθ d.dφ u j| ≤ M_tot := fun j ↦ by
    rw [hOpt_lin, Pi.add_apply]
    have hb0 : B * r ^ 3 ≤ B := (mul_le_mul_of_nonneg_left hr3_le1 hB).trans_eq (mul_one _)
    have hb1 : (B / cLo) * r ^ 2 ≤ B / cLo :=
      (mul_le_mul_of_nonneg_left hr2_le1 (by positivity)).trans_eq (mul_one _)
    have hb2 : (2 * B / cLo ^ 2) * r ≤ 2 * B / cLo ^ 2 :=
      (mul_le_mul_of_nonneg_left hr1 (by positivity)).trans_eq (mul_one _)
    have hnn1 : 0 ≤ B / cLo := by positivity
    have hnn2 : 0 ≤ 2 * B / cLo ^ 2 := by positivity
    refine (abs_add_le _ _).trans ?_
    fin_cases j
    · exact le_trans (add_le_add (hc0 0) he0) (by linarith)
    · exact le_trans (add_le_add (hc0 1) he1) (by linarith)
    · exact le_trans (add_le_add (hc0 2) he2) (by linarith)
    · exact le_trans (add_le_add (hc0 3) he3) (by linarith)
    · exact le_trans (add_le_add (hc0 4) he4) (by linarith)
    · exact le_trans (add_le_add (hc0 5) he5) (by linarith)
  have hst : ∀ m : Fin 9, avgQ m =
      c0 0 + c0 1 * ((stencil9 d m).θc - d.θc) + c0 2 * ((stencil9 d m).φc - d.φc) +
        c0 3 * ((stencil9 d m).θc - d.θc) ^ 2 + c0 4 * ((stencil9 d m).φc - d.φc) ^ 2 +
        c0 5 * ((stencil9 d m).θc - d.θc) * ((stencil9 d m).φc - d.φc) := fun m ↦ by
    obtain ⟨_, hθ, hφ⟩ := stencil9_center_diff d m
    exact gauss2x2_evalQuadBasis2D d (stencil9 d m) hθ hφ c0
  have hq0 : avgQ 0 = c0 0 := by
    rw [hst 0]; obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (stencil9_center_diff d 0).1
    dsimp only at h1 h2; rw [h1, h2]; ring
  have hq5 : (avgQ 5 - avgQ 0) / d.dθ = c0 1 + c0 3 * d.dθ := by
    rw [hst 5, hq0]; obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (stencil9_center_diff d 5).1
    dsimp only at h1 h2; rw [h1, h2]; field_simp [hdθ_pos.ne']; ring
  have hq4 : (avgQ 0 - avgQ 4) / d.dθ = c0 1 - c0 3 * d.dθ := by
    rw [hst 4, hq0]; obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (stencil9_center_diff d 4).1
    dsimp only at h1 h2; rw [h1, h2]; field_simp [hdθ_pos.ne']; ring
  have hq2 : (avgQ 2 - avgQ 0) / d.dφ = c0 2 + c0 4 * d.dφ := by
    rw [hst 2, hq0]; obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (stencil9_center_diff d 2).1
    dsimp only at h1 h2; rw [h1, h2]; field_simp [hdφ_pos.ne']; ring
  have hq7 : (avgQ 7 - avgQ 0) / d.dφ = -c0 2 + c0 4 * d.dφ := by
    rw [hst 7, hq0]; obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (stencil9_center_diff d 7).1
    dsimp only at h1 h2; rw [h1, h2]; field_simp [hdφ_pos.ne']; ring
  have hdir_est {a b w e1 e2 : ℝ} (ha : |a| ≤ M0) (hb : |b| ≤ M0)
      (hw : w ≤ C0p * r) (hw0_pos : 0 < w) (hinv : r / w ≤ 1 / cLo)
      (he1' : |e1| ≤ B * r ^ 3) (he2' : |e2| ≤ B * r ^ 3) :
      |(a + b * w) + (e1 - e2) / w| ≤ M_tot := by
    have hbw : |b * w| ≤ M0 * C0p := by
      rw [abs_mul, abs_of_nonneg hw0_pos.le]
      have hw1 : w ≤ C0p := hw.trans ((mul_le_mul_of_nonneg_left hr1 hC0p).trans_eq (mul_one _))
      exact mul_le_mul hb hw1 hw0_pos.le hM0
    have herr_div : |(e1 - e2) / w| ≤ 2 * B / cLo := by
      rw [abs_div, abs_of_pos hw0_pos]
      calc |e1 - e2| / w ≤ (2 * B * r ^ 3) / w :=
            div_le_div_of_nonneg_right (by linarith [abs_sub e1 e2]) hw0_pos.le
        _ = 2 * B * (r / w) * r ^ 2 := by ring
        _ ≤ 2 * B * (1 / cLo) * 1 := by gcongr
        _ = 2 * B / cLo := by ring
    calc |(a + b * w) + (e1 - e2) / w|
        ≤ |a + b * w| + |(e1 - e2) / w| := abs_add_le _ _
      _ ≤ (|a| + |b * w|) + 2 * B / cLo := add_le_add (abs_add_le _ _) herr_div
      _ ≤ M_tot := by linarith
  have h0_tot : |u 0| ≤ M_tot := by
    rw [hu_eq, Pi.add_apply, hq0]
    refine (abs_add_le _ _).trans ?_
    have hbr : B * r ^ 3 ≤ B := (mul_le_mul_of_nonneg_left hr3_le1 hB).trans_eq (mul_one _)
    linarith [hc0 0, herr 0, mul_nonneg hM0 hC0p, show (0 : ℝ) ≤ 2 * B / cLo by positivity]
  have h50 : |(u 5 - u 0) / d.dθ| ≤ M_tot := by
    rw [show (u 5 - u 0) / d.dθ = (c0 1 + c0 3 * d.dθ) + (err 5 - err 0) / d.dθ from by
      rw [← hq5]; dsimp only [u]; ring]
    exact hdir_est (hc0 1) (hc0 3) hθHi hdθ_pos hθInv (herr 5) (herr 0)
  have h04 : |(u 0 - u 4) / d.dθ| ≤ M_tot := by
    rw [show (u 0 - u 4) / d.dθ = (c0 1 + (-c0 3) * d.dθ) + (err 0 - err 4) / d.dθ from by
      rw [show c0 1 + (-c0 3) * d.dθ = c0 1 - c0 3 * d.dθ by ring, ← hq4]; dsimp only [u]; ring]
    exact hdir_est (hc0 1) (by rw [abs_neg]; exact hc0 3) hθHi hdθ_pos hθInv (herr 0) (herr 4)
  have h20 : |(u 2 - u 0) / d.dφ| ≤ M_tot := by
    rw [show (u 2 - u 0) / d.dφ = (c0 2 + c0 4 * d.dφ) + (err 2 - err 0) / d.dφ from by
      rw [← hq2]; dsimp only [u]; ring]
    exact hdir_est (hc0 2) (hc0 4) hφHi hdφ_pos hφInv (herr 2) (herr 0)
  have h07 : |(u 0 - u 7) / d.dφ| ≤ M_tot := by
    rw [show (u 0 - u 7) / d.dφ = (c0 2 + (-c0 4) * d.dφ) + (err 0 - err 7) / d.dφ from by
      rw [show c0 2 + (-c0 4) * d.dφ = -(-c0 2 + c0 4 * d.dφ) by ring, ← hq7]
      dsimp only [u]; ring]
    exact hdir_est (hc0 2) (by rw [abs_neg]; exact hc0 4) hφHi hdφ_pos hφInv (herr 0) (herr 7)
  have hDir_tot := cwenoDirCoeffs2D_abs_le d.dθ d.dφ M_tot u h0_tot h50 h04 h20 h07
  have hcw := cwenoCoeffs2D_sub_opt_le εWeno d.θc d.φc d.dθ d.dφ M_tot hε hdθ_pos hdφ_pos hdθ1
    hdφ1 hMtot0 u hOpt_tot hDir_tot
  have hdd_le : d.dθ * d.dφ ≤ C0p ^ 2 * r ^ 2 :=
    (mul_le_mul hθHi hφHi hdφ_pos.le (by positivity)).trans_eq (by ring)
  have hr8_le3 : r ^ 8 ≤ r ^ 3 := by
    have hr5 : r ^ 5 ≤ 1 := pow_le_one₀ hr.le hr1
    calc r ^ 8 = r ^ 3 * r ^ 5 := by ring
      _ ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left hr5 (by positivity)
      _ = r ^ 3 := mul_one _
  have hCw_bnd : ∀ j : Fin 6, |cHat j - cwenoOptCoeffs2D d.dθ d.dφ u j| ≤ Cw * r ^ 3 := fun j ↦ by
    calc |cHat j - cwenoOptCoeffs2D d.dθ d.dφ u j|
        ≤ (3 * M_tot / εWeno) * (405 * M_tot ^ 2 * (d.dθ * d.dφ)) ^ 4 := hcw.2.2 j
      _ ≤ (3 * M_tot / εWeno) * (405 * M_tot ^ 2 * (C0p ^ 2 * r ^ 2)) ^ 4 := by gcongr
      _ = Cw * r ^ 8 := by rw [← hCw_eq]; ring
      _ ≤ Cw * r ^ 3 := by gcongr
  have hsplit (j : Fin 6) : |(cHat - c0) j| ≤
      Cw * r ^ 3 + |cwenoOptCoeffs2D d.dθ d.dφ err j| := by
    rw [Pi.sub_apply]
    have heq := congrFun hOpt_lin j; rw [Pi.add_apply] at heq
    rw [show cHat j - c0 j =
      (cHat j - cwenoOptCoeffs2D d.dθ d.dφ u j) + cwenoOptCoeffs2D d.dθ d.dφ err j by linarith]
    exact (abs_add_le _ _).trans (add_le_add (hCw_bnd j) le_rfl)
  have hc0' : |(cHat - c0) 0| ≤ K0 * r ^ 3 := by
    calc |(cHat - c0) 0| ≤ Cw * r ^ 3 + B * r ^ 3 := by linarith [hsplit 0, he0]
      _ = K0 * r ^ 3 := by rw [← hK0_eq]; ring
  have hc1' : |(cHat - c0) 1| ≤ K1 * r ^ 2 := by
    calc |(cHat - c0) 1| ≤ Cw * r ^ 3 + (B / cLo) * r ^ 2 := by linarith [hsplit 1, he1]
      _ ≤ Cw * r ^ 2 + (B / cLo) * r ^ 2 := by gcongr
      _ = K1 * r ^ 2 := by rw [← hK1_eq]; ring
  have hc2' : |(cHat - c0) 2| ≤ K1 * r ^ 2 := by
    calc |(cHat - c0) 2| ≤ Cw * r ^ 3 + (B / cLo) * r ^ 2 := by linarith [hsplit 2, he2]
      _ ≤ Cw * r ^ 2 + (B / cLo) * r ^ 2 := by gcongr
      _ = K1 * r ^ 2 := by rw [← hK1_eq]; ring
  have hc3' : |(cHat - c0) 3| ≤ K2 * r := by
    calc |(cHat - c0) 3| ≤ Cw * r ^ 3 + (2 * B / cLo ^ 2) * r := by linarith [hsplit 3, he3]
      _ ≤ Cw * r + (2 * B / cLo ^ 2) * r := by gcongr
      _ = K2 * r := by rw [← hK2_eq]; ring
  have hc4' : |(cHat - c0) 4| ≤ K2 * r := by
    calc |(cHat - c0) 4| ≤ Cw * r ^ 3 + (2 * B / cLo ^ 2) * r := by linarith [hsplit 4, he4]
      _ ≤ Cw * r + (2 * B / cLo ^ 2) * r := by gcongr
      _ = K2 * r := by rw [← hK2_eq]; ring
  have hc5' : |(cHat - c0) 5| ≤ K2 * r := by
    calc |(cHat - c0) 5| ≤ Cw * r ^ 3 + (2 * B / cLo ^ 2) * r := by linarith [hsplit 5, he5]
      _ ≤ Cw * r + (2 * B / cLo ^ 2) * r := by gcongr
      _ = K2 * r := by rw [← hK2_eq]; ring
  refine ⟨⟨hc0', hc1', hc2', hc3', hc4', hc5'⟩, fun x hx1 hx2 ↦ ?_⟩
  have hdx : |x.1 - d.θc| ≤ 2 * C0p * r := hx1.trans (by linarith)
  have hdy : |x.2 - d.φc| ≤ 2 * C0p * r := hx2.trans (by linarith)
  have hdx_sq : |(x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12| ≤ 4 * C0p ^ 2 * r ^ 2 := by
    have h1 : (x.1 - d.θc) ^ 2 ≤ 4 * C0p ^ 2 * r ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hdx 2).trans_eq (by ring)
    have h2 : d.dθ ^ 2 / 12 ≤ 4 * C0p ^ 2 * r ^ 2 := by
      have hd := pow_le_pow_left₀ hdθ_pos.le hθHi 2
      rw [mul_pow] at hd; linarith [sq_nonneg d.dθ]
    exact abs_le.mpr ⟨by linarith [sq_nonneg (x.1 - d.θc)], by linarith [sq_nonneg d.dθ]⟩
  have hdy_sq : |(x.2 - d.φc) ^ 2 - d.dφ ^ 2 / 12| ≤ 4 * C0p ^ 2 * r ^ 2 := by
    have h1 : (x.2 - d.φc) ^ 2 ≤ 4 * C0p ^ 2 * r ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hdy 2).trans_eq (by ring)
    have h2 : d.dφ ^ 2 / 12 ≤ 4 * C0p ^ 2 * r ^ 2 := by
      have hd := pow_le_pow_left₀ hdφ_pos.le hφHi 2
      rw [mul_pow] at hd; linarith [sq_nonneg d.dφ]
    exact abs_le.mpr ⟨by linarith [sq_nonneg (x.2 - d.φc)], by linarith [sq_nonneg d.dφ]⟩
  have hdxy : |(x.1 - d.θc) * (x.2 - d.φc)| ≤ 4 * C0p ^ 2 * r ^ 2 := by
    rw [abs_mul]
    calc |x.1 - d.θc| * |x.2 - d.φc|
        ≤ (2 * C0p * r) * (2 * C0p * r) := mul_le_mul hdx hdy (abs_nonneg _) (by positivity)
      _ = 4 * C0p ^ 2 * r ^ 2 := by ring
  have hval : |cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ x u -
      evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 x| ≤ Kv * r ^ 3 := by
    rw [← evalQuadBasis2D_cwenoCoeffs2D εWeno τ d.θc d.φc d.dθ d.dφ u x]
    have hsub : evalQuadBasis2D d.θc d.φc d.dθ d.dφ cHat x -
        evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 x =
        (cHat - c0) 0 + (cHat - c0) 1 * (x.1 - d.θc) + (cHat - c0) 2 * (x.2 - d.φc) +
          (cHat - c0) 3 * ((x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12) +
          (cHat - c0) 4 * ((x.2 - d.φc) ^ 2 - d.dφ ^ 2 / 12) +
          (cHat - c0) 5 * ((x.1 - d.θc) * (x.2 - d.φc)) := by
      simp only [evalQuadBasis2D_def, Pi.sub_apply]; ring
    rw [hsub]
    have t1 : |(cHat - c0) 1 * (x.1 - d.θc)| ≤ (K1 * r ^ 2) * (2 * C0p * r) := by
      rw [abs_mul]; exact mul_le_mul hc1' hdx (abs_nonneg _) (by positivity)
    have t2 : |(cHat - c0) 2 * (x.2 - d.φc)| ≤ (K1 * r ^ 2) * (2 * C0p * r) := by
      rw [abs_mul]; exact mul_le_mul hc2' hdy (abs_nonneg _) (by positivity)
    have t3 : |(cHat - c0) 3 * ((x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12)| ≤
        (K2 * r) * (4 * C0p ^ 2 * r ^ 2) := by
      rw [abs_mul]; exact mul_le_mul hc3' hdx_sq (abs_nonneg _) (by positivity)
    have t4 : |(cHat - c0) 4 * ((x.2 - d.φc) ^ 2 - d.dφ ^ 2 / 12)| ≤
        (K2 * r) * (4 * C0p ^ 2 * r ^ 2) := by
      rw [abs_mul]; exact mul_le_mul hc4' hdy_sq (abs_nonneg _) (by positivity)
    have t5 : |(cHat - c0) 5 * ((x.1 - d.θc) * (x.2 - d.φc))| ≤
        (K2 * r) * (4 * C0p ^ 2 * r ^ 2) := by
      rw [abs_mul]; exact mul_le_mul hc5' hdxy (abs_nonneg _) (by positivity)
    have ha := abs_add_le ((cHat - c0) 0 + (cHat - c0) 1 * (x.1 - d.θc) +
      (cHat - c0) 2 * (x.2 - d.φc) + (cHat - c0) 3 * ((x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12) +
      (cHat - c0) 4 * ((x.2 - d.φc) ^ 2 - d.dφ ^ 2 / 12))
      ((cHat - c0) 5 * ((x.1 - d.θc) * (x.2 - d.φc)))
    have hb := abs_add_le ((cHat - c0) 0 + (cHat - c0) 1 * (x.1 - d.θc) +
      (cHat - c0) 2 * (x.2 - d.φc) + (cHat - c0) 3 * ((x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12))
      ((cHat - c0) 4 * ((x.2 - d.φc) ^ 2 - d.dφ ^ 2 / 12))
    have hc := abs_add_le ((cHat - c0) 0 + (cHat - c0) 1 * (x.1 - d.θc) +
      (cHat - c0) 2 * (x.2 - d.φc)) ((cHat - c0) 3 * ((x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12))
    have hd := abs_add_le ((cHat - c0) 0 + (cHat - c0) 1 * (x.1 - d.θc))
      ((cHat - c0) 2 * (x.2 - d.φc))
    have he := abs_add_le ((cHat - c0) 0) ((cHat - c0) 1 * (x.1 - d.θc))
    calc _ ≤ (K0 + 4 * C0p * K1 + 12 * C0p ^ 2 * K2) * r ^ 3 := by linarith
      _ = Kv * r ^ 3 := by rw [hKv_eq]
  have hdθ_val : |deriv (fun θ' ↦ cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ (θ', x.2) u) x.1 -
      deriv (fun θ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 (θ', x.2)) x.1| ≤ Kd * r ^ 2 := by
    have hslice : (fun θ' ↦ cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ (θ', x.2) u) =
        fun θ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ cHat (θ', x.2) :=
      funext fun θ' ↦ (evalQuadBasis2D_cwenoCoeffs2D εWeno τ d.θc d.φc d.dθ d.dφ u (θ', x.2)).symm
    rw [hslice, deriv_evalQuadBasis2D_theta, deriv_evalQuadBasis2D_theta]
    have hsub : (cHat 1 + 2 * cHat 3 * (x.1 - d.θc) + cHat 5 * (x.2 - d.φc)) -
        (c0 1 + 2 * c0 3 * (x.1 - d.θc) + c0 5 * (x.2 - d.φc)) =
        (cHat - c0) 1 + 2 * ((cHat - c0) 3 * (x.1 - d.θc)) + (cHat - c0) 5 * (x.2 - d.φc) := by
      simp only [Pi.sub_apply]; ring
    rw [hsub]
    have t3 : |(cHat - c0) 3 * (x.1 - d.θc)| ≤ (K2 * r) * (2 * C0p * r) := by
      rw [abs_mul]; exact mul_le_mul hc3' hdx (abs_nonneg _) (by positivity)
    have t5 : |(cHat - c0) 5 * (x.2 - d.φc)| ≤ (K2 * r) * (2 * C0p * r) := by
      rw [abs_mul]; exact mul_le_mul hc5' hdy (abs_nonneg _) (by positivity)
    have ha := abs_add_le ((cHat - c0) 1 + 2 * ((cHat - c0) 3 * (x.1 - d.θc)))
      ((cHat - c0) 5 * (x.2 - d.φc))
    have hb := abs_add_le ((cHat - c0) 1) (2 * ((cHat - c0) 3 * (x.1 - d.θc)))
    rw [abs_mul, Nat.abs_ofNat] at hb
    calc _ ≤ (K1 + 6 * C0p * K2) * r ^ 2 := by linarith
      _ = Kd * r ^ 2 := by rw [hKd_eq]
  have hdφ_val : |deriv (fun φ' ↦ cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ (x.1, φ') u) x.2 -
      deriv (fun φ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 (x.1, φ')) x.2| ≤ Kd * r ^ 2 := by
    have hslice : (fun φ' ↦ cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ (x.1, φ') u) =
        fun φ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ cHat (x.1, φ') :=
      funext fun φ' ↦ (evalQuadBasis2D_cwenoCoeffs2D εWeno τ d.θc d.φc d.dθ d.dφ u (x.1, φ')).symm
    rw [hslice, deriv_evalQuadBasis2D_phi, deriv_evalQuadBasis2D_phi]
    have hsub : (cHat 2 + 2 * cHat 4 * (x.2 - d.φc) + cHat 5 * (x.1 - d.θc)) -
        (c0 2 + 2 * c0 4 * (x.2 - d.φc) + c0 5 * (x.1 - d.θc)) =
        (cHat - c0) 2 + 2 * ((cHat - c0) 4 * (x.2 - d.φc)) + (cHat - c0) 5 * (x.1 - d.θc) := by
      simp only [Pi.sub_apply]; ring
    rw [hsub]
    have t4 : |(cHat - c0) 4 * (x.2 - d.φc)| ≤ (K2 * r) * (2 * C0p * r) := by
      rw [abs_mul]; exact mul_le_mul hc4' hdy (abs_nonneg _) (by positivity)
    have t5 : |(cHat - c0) 5 * (x.1 - d.θc)| ≤ (K2 * r) * (2 * C0p * r) := by
      rw [abs_mul]; exact mul_le_mul hc5' hdx (abs_nonneg _) (by positivity)
    have ha := abs_add_le ((cHat - c0) 2 + 2 * ((cHat - c0) 4 * (x.2 - d.φc)))
      ((cHat - c0) 5 * (x.1 - d.θc))
    have hb := abs_add_le ((cHat - c0) 2) (2 * ((cHat - c0) 4 * (x.2 - d.φc)))
    rw [abs_mul, Nat.abs_ofNat] at hb
    calc _ ≤ (K1 + 6 * C0p * K2) * r ^ 2 := by linarith
      _ = Kd * r ^ 2 := by rw [hKd_eq]
  exact ⟨hval, hdθ_val, hdφ_val⟩

/-- Master CWENO-Z approximation theorem for perturbed zero-mean $\mathbb{P}_2$ stencil data
`u k = avg9 (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c₀) + err k`: if `|c₀ j| ≤ M₀`,
`c_lo * r ≤ d.dθ, d.dφ ≤ C₀ * r ≤ 1` with `0 < r ≤ 1`, and `|err k| ≤ B * r ^ 3`, then the
CWENO-Z polynomial `cwenoRecon2D` approximates `evalQuadBasis2D ... c₀` to $\mathcal{O}(r^3)$ in
value and $\mathcal{O}(r^2)$ in both first partial derivatives across `[d.θc ± 2 d.dθ] ×
[d.φc ± 2 d.dφ]`. -/
theorem cwenoRecon2D_of_quad_plus_err (εWeno cLo C0 M0 B : ℝ)
    (hε : 0 < εWeno) (hcLo : 0 < cLo) (hM0 : 0 ≤ M0) (hB : 0 ≤ B) :
    ∃ K0 K1 K2 Kv Kd : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ Kv ∧ 0 ≤ Kd ∧
      ∀ (d : CartesianCell2D) (r : ℝ) (c0 : Fin 6 → ℝ) (err : Fin 9 → ℝ),
        0 < r → r ≤ 1 → d.dθ ≤ 1 → d.dφ ≤ 1 →
        cLo * r ≤ d.dθ → d.dθ ≤ C0 * r → cLo * r ≤ d.dφ → d.dφ ≤ C0 * r →
        (∀ j : Fin 6, |c0 j| ≤ M0) → (∀ k : Fin 9, |err k| ≤ B * r ^ 3) →
        let u : Fin 9 → ℝ := fun k ↦
          gauss2x2CellRule.applyOn (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0) + err k
        let τ := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ u)
        let cHat := cwenoCoeffs2D εWeno τ d.θc d.φc d.dθ d.dφ u
        (|(cHat - c0) 0| ≤ K0 * r ^ 3 ∧
         |(cHat - c0) 1| ≤ K1 * r ^ 2 ∧ |(cHat - c0) 2| ≤ K1 * r ^ 2 ∧
         |(cHat - c0) 3| ≤ K2 * r ∧ |(cHat - c0) 4| ≤ K2 * r ∧ |(cHat - c0) 5| ≤ K2 * r) ∧
        ∀ x : ℝ × ℝ, |x.1 - d.θc| ≤ 2 * d.dθ → |x.2 - d.φc| ≤ 2 * d.dφ →
          |cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ x u -
              evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 x| ≤ Kv * r ^ 3 ∧
          |deriv (fun θ' ↦ cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ (θ', x.2) u) x.1 -
              deriv (fun θ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 (θ', x.2)) x.1| ≤
            Kd * r ^ 2 ∧
          |deriv (fun φ' ↦ cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ (x.1, φ') u) x.2 -
              deriv (fun φ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 (x.1, φ')) x.2| ≤
            Kd * r ^ 2 := by
  let C0p := max C0 0
  let M_dir := M0 + M0 * C0p + B + 2 * B / cLo
  let M_opt := M0 + B + B / cLo + 2 * B / cLo ^ 2
  let M_tot := max M_dir M_opt
  let Cw := (3 * M_tot / εWeno) * (405 * M_tot ^ 2 * C0p ^ 2) ^ 4
  let K0 := B + Cw
  let K1 := B / cLo + Cw
  let K2 := 2 * B / cLo ^ 2 + Cw
  let Kv := K0 + 4 * C0p * K1 + 12 * C0p ^ 2 * K2
  let Kd := K1 + 6 * C0p * K2
  refine ⟨K0, K1, K2, Kv, Kd, by positivity, by positivity, by positivity, by positivity,
    by positivity, fun d r c0 err hr hr1 hdθ1 hdφ1 hθLo hθHi hφLo hφHi hc0 herr ↦ ?_⟩
  exact cwenoRecon2D_of_quad_plus_err_aux εWeno cLo C0p M0 B M_dir M_opt M_tot Cw
    K0 K1 K2 Kv Kd hε hcLo (le_max_right _ _) hM0 hB (by positivity) (by positivity)
    (by positivity) (by positivity) le_rfl le_rfl (le_max_left _ _) (le_max_right _ _) rfl rfl
    rfl rfl rfl rfl d r c0 err hr hr1 hdθ1 hdφ1 hθLo
    (hθHi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le))
    hφLo (hφHi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)) hc0 herr

/-! ### 4. Trigonometric Taylor Remainders and CWENO Reconstruction of $K \cos\varphi$ -/

private lemma abs_taylor2_lt_aux (f f' f'' : ℝ → ℝ) (M2 : ℝ) (_hM2 : 0 ≤ M2)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hb : ∀ t, |f'' t| ≤ M2) {x0 x : ℝ} (hx : x0 < x) :
    |f x - (f x0 + f' x0 * (x - x0))| ≤ (M2 / 2) * |x - x0| ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ f t - (f x0 + f' x0 * (t - x0))
  let h : ℝ → ℝ := fun t ↦ (t - x0) ^ 2
  have hg : ∀ t, HasDerivAt g (f' t - f' x0) t := fun t ↦ by
    have h1 := ((hasDerivAt_id' t).sub_const x0).const_mul (f' x0)
    have h2 : HasDerivAt g (f' t - f' x0) t :=
      ((hf t).sub ((hasDerivAt_const t (f x0)).add h1)).congr_deriv (by ring)
    exact h2
  have hh : ∀ t, HasDerivAt h (2 * (t - x0)) t := fun t ↦
    (((hasDerivAt_id' t).sub_const x0).pow 2).congr_deriv (by norm_num)
  have hcontG : ContinuousOn g (Set.Icc x0 x) :=
    fun t _ ↦ (hg t).continuousAt.continuousWithinAt
  have hcontH : ContinuousOn h (Set.Icc x0 x) :=
    fun t _ ↦ (hh t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g (fun t ↦ f' t - f' x0)
    hx hcontG (fun t _ ↦ hg t) h (fun t ↦ 2 * (t - x0)) hcontH (fun t _ ↦ hh t)
  have hcontF' : ContinuousOn f' (Set.Icc x0 c) :=
    fun t _ ↦ (hf' t).continuousAt.continuousWithinAt
  obtain ⟨d, _, hd_slope⟩ := exists_hasDerivAt_eq_slope f' f'' hc.1 hcontF' (fun t _ ↦ hf' t)
  have hc_pos : 0 < c - x0 := sub_pos.mpr hc.1
  have hf'_bnd : |f' c - f' x0| ≤ M2 * (c - x0) := by
    have heq : f' c - f' x0 = f'' d * (c - x0) := by
      rw [hd_slope, div_mul_cancel₀ _ hc_pos.ne']
    rw [heq, abs_mul, abs_of_pos hc_pos]; exact mul_le_mul_of_nonneg_right (hb d) hc_pos.le
  have hg0 : g x0 = 0 := by dsimp [g]; ring
  have hh0 : h x0 = 0 := by dsimp [h]; ring
  rw [hg0, hh0, sub_zero, sub_zero] at hratio
  have hnorm : |g x| * (2 * (c - x0)) = |x - x0| ^ 2 * |f' c - f' x0| := by
    have heq := congrArg abs hratio
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * (c - x0)),
      show |h x| = |x - x0| ^ 2 from by dsimp [h]; rw [abs_pow]] at heq
    exact heq.symm
  have hle : |g x| * (2 * (c - x0)) ≤ (M2 / 2 * |x - x0| ^ 2) * (2 * (c - x0)) := by
    calc |g x| * (2 * (c - x0)) = |x - x0| ^ 2 * |f' c - f' x0| := hnorm
      _ ≤ |x - x0| ^ 2 * (M2 * (c - x0)) := mul_le_mul_of_nonneg_left hf'_bnd (sq_nonneg _)
      _ = (M2 / 2 * |x - x0| ^ 2) * (2 * (c - x0)) := by ring
  exact le_of_mul_le_mul_right hle (by positivity : 0 < 2 * (c - x0))

/-- Second-order Lagrange Taylor remainder bound for globally $C^2$ functions with
$|f''| \le M_2$. -/
theorem abs_taylor2_le (f f' f'' : ℝ → ℝ) (M2 : ℝ) (hM2 : 0 ≤ M2)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hb : ∀ t, |f'' t| ≤ M2) (x0 x : ℝ) :
    |f x - (f x0 + f' x0 * (x - x0))| ≤ (M2 / 2) * |x - x0| ^ 2 := by
  rcases lt_trichotomy x0 x with hlt | rfl | hgt
  · exact abs_taylor2_lt_aux f f' f'' M2 hM2 hf hf' hb hlt
  · simp
  · have hf_neg : ∀ t, HasDerivAt (fun u ↦ f (-u)) (-f' (-t)) t := fun t ↦ by
      have h := (hf (-t)).comp t ((hasDerivAt_id' t).neg)
      exact h.congr_deriv (by ring)
    have hf'_neg : ∀ t, HasDerivAt (fun u ↦ -f' (-u)) (f'' (-t)) t := fun t ↦ by
      have h := ((hf' (-t)).comp t ((hasDerivAt_id' t).neg)).neg
      exact h.congr_deriv (by ring)
    have hlt' : -x0 < -x := neg_lt_neg hgt
    have hres := abs_taylor2_lt_aux (fun u ↦ f (-u)) (fun u ↦ -f' (-u)) (fun u ↦ f'' (-u))
      M2 hM2 hf_neg hf'_neg (fun t ↦ hb (-t)) hlt'
    have heq1 : f x - (f x0 + f' x0 * (x - x0)) =
        f (-(-x)) - (f (-(-x0)) + -f' (-(-x0)) * (-x - -x0)) := by ring
    have heq2 : |x - x0| = |-x - -x0| := by
      rw [show -x - -x0 = -(x - x0) by ring, abs_neg]
    rw [heq1, heq2]; exact hres

/-- Third-order Lagrange Taylor remainder bound for globally $C^3$ functions with
$|f'''| \le M_3$. -/
theorem abs_taylor3_le (f f' f'' f''' : ℝ → ℝ) (M3 : ℝ) (hM3 : 0 ≤ M3)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t, HasDerivAt f'' (f''' t) t) (hb : ∀ t, |f''' t| ≤ M3) (x0 x : ℝ) :
    |f x - (f x0 + f' x0 * (x - x0) + (f'' x0 / 2) * (x - x0) ^ 2)| ≤
      (M3 / 6) * |x - x0| ^ 3 := by
  suffices hpos : ∀ (g g' g'' g''' : ℝ → ℝ) (x0 y : ℝ),
      (∀ t, HasDerivAt g (g' t) t) → (∀ t, HasDerivAt g' (g'' t) t) →
      (∀ t, HasDerivAt g'' (g''' t) t) → (∀ t, |g''' t| ≤ M3) → x0 < y →
      |g y - (g x0 + g' x0 * (y - x0) + (g'' x0 / 2) * (y - x0) ^ 2)| ≤
        (M3 / 6) * |y - x0| ^ 3 by
    rcases lt_trichotomy x0 x with hlt | rfl | hgt
    · exact hpos f f' f'' f''' x0 x hf hf' hf'' hb hlt
    · simp
    · have h1 : ∀ t, HasDerivAt (fun u ↦ f (-u)) (-f' (-t)) t := fun t ↦
        ((hf (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv (by ring)
      have h2 : ∀ t, HasDerivAt (fun u ↦ -f' (-u)) (f'' (-t)) t := fun t ↦
        (((hf' (-t)).comp t (hasDerivAt_id' t).neg).neg).congr_deriv (by ring)
      have h3 : ∀ t, HasDerivAt (fun u ↦ f'' (-u)) (-f''' (-t)) t := fun t ↦
        ((hf'' (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv (by ring)
      have hres := hpos _ _ _ _ (-x0) (-x) h1 h2 h3
        (fun t ↦ by rw [abs_neg]; exact hb (-t)) (neg_lt_neg hgt)
      have heq1 : f x - (f x0 + f' x0 * (x - x0) + f'' x0 / 2 * (x - x0) ^ 2) =
          f (-(-x)) - (f (-(-x0)) + -f' (-(-x0)) * (-x - -x0) +
            f'' (-(-x0)) / 2 * (-x - -x0) ^ 2) := by ring
      have heq2 : |x - x0| = |-x - -x0| := by
        rw [show -x - -x0 = -(x - x0) by ring, abs_neg]
      rw [heq1, heq2]; exact hres
  intro g g' g'' g''' x0 y hg hg' hg'' hgb hxy
  let R : ℝ → ℝ := fun t ↦ g t - (g x0 + g' x0 * (t - x0) + (g'' x0 / 2) * (t - x0) ^ 2)
  let R' : ℝ → ℝ := fun t ↦ g' t - (g' x0 + g'' x0 * (t - x0))
  let h : ℝ → ℝ := fun t ↦ (t - x0) ^ 3
  have hR : ∀ t, HasDerivAt R (R' t) t := fun t ↦ by
    have d1 := ((hasDerivAt_id' t).sub_const x0).const_mul (g' x0)
    have d2 := (((hasDerivAt_id' t).sub_const x0).pow 2).const_mul (g'' x0 / 2)
    exact ((hg t).sub (((hasDerivAt_const t (g x0)).add d1).add d2)).congr_deriv (by ring)
  have hh : ∀ t, HasDerivAt h (3 * (t - x0) ^ 2) t := fun t ↦
    (((hasDerivAt_id' t).sub_const x0).pow 3).congr_deriv (by norm_num)
  have hcontR : ContinuousOn R (Set.Icc x0 y) :=
    fun t _ ↦ (hR t).continuousAt.continuousWithinAt
  have hcontH : ContinuousOn h (Set.Icc x0 y) :=
    fun t _ ↦ (hh t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope R R' hxy
    hcontR (fun t _ ↦ hR t) h (fun t ↦ 3 * (t - x0) ^ 2) hcontH (fun t _ ↦ hh t)
  have hc_pos : 0 < c - x0 := sub_pos.mpr hc.1
  have hR0 : R x0 = 0 := by dsimp [R]; ring
  have hh0 : h x0 = 0 := by dsimp [h]; ring
  rw [hR0, hh0, sub_zero, sub_zero] at hratio
  have hRc : |R' c| ≤ (M3 / 2) * |c - x0| ^ 2 :=
    abs_taylor2_le g' g'' g''' M3 hM3 hg' hg'' hgb x0 c
  have hnorm : |R y| * (3 * (c - x0) ^ 2) = |y - x0| ^ 3 * |R' c| := by
    have heq := congrArg abs hratio
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 * (c - x0) ^ 2),
      show |h y| = |y - x0| ^ 3 from by dsimp [h]; rw [abs_pow]] at heq
    exact heq.symm
  rw [abs_of_pos hc_pos] at hRc
  have hle : |R y| * (3 * (c - x0) ^ 2) ≤ (M3 / 6 * |y - x0| ^ 3) * (3 * (c - x0) ^ 2) := by
    calc |R y| * (3 * (c - x0) ^ 2) = |y - x0| ^ 3 * |R' c| := hnorm
      _ ≤ |y - x0| ^ 3 * ((M3 / 2) * (c - x0) ^ 2) :=
          mul_le_mul_of_nonneg_left hRc (by positivity)
      _ = (M3 / 6 * |y - x0| ^ 3) * (3 * (c - x0) ^ 2) := by ring
  exact le_of_mul_le_mul_right hle (by positivity : 0 < 3 * (c - x0) ^ 2)

/-- Second-order Taylor bound for `Real.sin`:
$|\sin y - (\sin x + \cos x \,(y - x))| \le \frac{1}{2}|y - x|^2$. -/
theorem abs_sin_sub_affine_le (x y : ℝ) :
    |Real.sin y - (Real.sin x + Real.cos x * (y - x))| ≤ (1 / 2) * |y - x| ^ 2 :=
  abs_taylor2_le Real.sin Real.cos (fun t ↦ -Real.sin t) 1 zero_le_one
    Real.hasDerivAt_sin (fun t ↦ (Real.hasDerivAt_cos t).congr_deriv rfl)
    (fun t ↦ by rw [abs_neg]; exact Real.abs_sin_le_one t) x y

/-- Third-order Taylor bound for `Real.cos`:
$|\cos y - (\cos x - \sin x\,(y - x) - \frac{\cos x}{2}(y - x)^2)| \le \frac{1}{6}|y - x|^3$. -/
theorem abs_cos_sub_quad_le (x y : ℝ) :
    |Real.cos y - (Real.cos x - Real.sin x * (y - x) - (Real.cos x / 2) * (y - x) ^ 2)| ≤
      (1 / 6) * |y - x| ^ 3 := by
  have h := abs_taylor3_le Real.cos (fun t ↦ -Real.sin t) (fun t ↦ -Real.cos t) Real.sin
    1 zero_le_one Real.hasDerivAt_cos (fun t ↦ (Real.hasDerivAt_sin t).neg)
    (fun t ↦ (Real.hasDerivAt_cos t).neg.congr_deriv (by ring)) Real.abs_sin_le_one x y
  convert h using 2; ring

private lemma stencil9_phi_diff_le (d : CartesianCell2D) (k : Fin 9) :
    |(stencil9 d k).φc - d.φc| ≤ d.dφ := by
  fin_cases k
  · change |d.φc - d.φc| ≤ d.dφ; simp [d.hdφ.le]
  · change |(d.φc + d.dφ) - d.φc| ≤ d.dφ; rw [add_sub_cancel_left, abs_of_pos d.hdφ]
  · change |(d.φc + d.dφ) - d.φc| ≤ d.dφ; rw [add_sub_cancel_left, abs_of_pos d.hdφ]
  · change |(d.φc + d.dφ) - d.φc| ≤ d.dφ; rw [add_sub_cancel_left, abs_of_pos d.hdφ]
  · change |d.φc - d.φc| ≤ d.dφ; simp [d.hdφ.le]
  · change |d.φc - d.φc| ≤ d.dφ; simp [d.hdφ.le]
  · change |(d.φc - d.dφ) - d.φc| ≤ d.dφ
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos d.hdφ]
  · change |(d.φc - d.dφ) - d.φc| ≤ d.dφ
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos d.hdφ]
  · change |(d.φc - d.dφ) - d.φc| ≤ d.dφ
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos d.hdφ]

/-- Third-order value and second-order gradient approximation by `cwenoRecon2D` of the metric
function $K \sigma(\varphi) = K \cos\varphi$ on `[d.θc ± 2 d.dθ] × [d.φc ± 2 d.dφ]`. -/
theorem cwenoRecon2D_cos_bound (εWeno cLo C0 K : ℝ) (hε : 0 < εWeno) (hcLo : 0 < cLo) :
    ∃ Kv Kd : ℝ, 0 ≤ Kv ∧ 0 ≤ Kd ∧
      ∀ (d : CartesianCell2D) (r : ℝ),
        0 < r → r ≤ 1 → d.dθ ≤ 1 → d.dφ ≤ 1 →
        cLo * r ≤ d.dθ → d.dθ ≤ C0 * r → cLo * r ≤ d.dφ → d.dφ ≤ C0 * r →
        let u : Fin 9 → ℝ := fun k ↦
          gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ K * sigmaCoord y.2)
        let τ := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ u)
        ∀ x : ℝ × ℝ, |x.1 - d.θc| ≤ 2 * d.dθ → |x.2 - d.φc| ≤ 2 * d.dφ →
          |cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ x u - K * sigmaCoord x.2| ≤ Kv * r ^ 3 ∧
          |deriv (fun θ' ↦ cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ (θ', x.2) u) x.1| ≤
            Kd * r ^ 2 ∧
          |deriv (fun φ' ↦ cwenoRecon2D εWeno τ d.θc d.φc d.dθ d.dφ (x.1, φ') u) x.2 -
              K * (-Real.sin x.2)| ≤ Kd * r ^ 2 := by
  let C0p := max C0 0
  let M0 := 2 * |K|
  let B := |K| * (4 / 3) * C0p ^ 3
  obtain ⟨_, _, _, Kv0, Kd0, _, _, _, hKv0, hKd0, hcw⟩ :=
    cwenoRecon2D_of_quad_plus_err εWeno cLo C0p M0 B hε hcLo (by positivity) (by positivity)
  let Kv := Kv0 + |K| * (4 / 3) * C0p ^ 3
  let Kd := Kd0 + |K| * 2 * C0p ^ 2
  refine ⟨Kv, Kd, by positivity, by positivity, fun d r hr hr1 hdθ1 hdφ1 hθLo hθHi hφLo hφHi ↦ ?_⟩
  intro u τ x hx1 hx2
  have hθHi' : d.dθ ≤ C0p * r := hθHi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
  have hφHi' : d.dφ ≤ C0p * r := hφHi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
  let c0 : Fin 6 → ℝ :=
    ![K * (Real.cos d.φc - (Real.cos d.φc / 2) * (d.dφ ^ 2 / 12)),
      0, K * (-Real.sin d.φc), 0, K * (-(Real.cos d.φc / 2)), 0]
  have hc0_0 : c0 0 = K * (Real.cos d.φc - (Real.cos d.φc / 2) * (d.dφ ^ 2 / 12)) := rfl
  have hc0_1 : c0 1 = 0 := rfl
  have hc0_2 : c0 2 = K * (-Real.sin d.φc) := rfl
  have hc0_3 : c0 3 = 0 := rfl
  have hc0_4 : c0 4 = K * (-(Real.cos d.φc / 2)) := rfl
  have hc0_5 : c0 5 = 0 := rfl
  have hc0 : ∀ j : Fin 6, |c0 j| ≤ M0 := fun j ↦ by
    have hcos := Real.abs_cos_le_one d.φc
    have hsin := Real.abs_sin_le_one d.φc
    have hd2 : d.dφ ^ 2 ≤ 1 := pow_le_one₀ d.hdφ.le hdφ1
    dsimp only [M0]
    fin_cases j
    · change |c0 0| ≤ 2 * |K|; rw [hc0_0, abs_mul]
      have hb : |Real.cos d.φc - (Real.cos d.φc / 2) * (d.dφ ^ 2 / 12)| ≤ 2 := by
        calc _ ≤ |Real.cos d.φc| + |Real.cos d.φc / 2 * (d.dφ ^ 2 / 12)| := abs_sub _ _
          _ ≤ 1 + 1 / 2 * (1 / 12) := by
              rw [abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_nonneg (sq_nonneg d.dφ)]
              gcongr
          _ ≤ 2 := by norm_num
      exact (mul_le_mul_of_nonneg_left hb (abs_nonneg K)).trans (by linarith [abs_nonneg K])
    · change |c0 1| ≤ 2 * |K|; rw [hc0_1, abs_zero]; positivity
    · change |c0 2| ≤ 2 * |K|; rw [hc0_2, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left hsin (abs_nonneg K)).trans (by linarith [abs_nonneg K])
    · change |c0 3| ≤ 2 * |K|; rw [hc0_3, abs_zero]; positivity
    · change |c0 4| ≤ 2 * |K|
      rw [hc0_4, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (mul_le_mul_of_nonneg_left (show |Real.cos d.φc| / 2 ≤ 2 by linarith)
        (abs_nonneg K)).trans (by linarith [abs_nonneg K])
    · change |c0 5| ≤ 2 * |K|; rw [hc0_5, abs_zero]; positivity
  have hpt_err (y : ℝ × ℝ) (hy : |y.2 - d.φc| ≤ 2 * C0p * r) :
      |K * sigmaCoord y.2 - evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 y| ≤ B * r ^ 3 := by
    have heval : evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 y =
        K * (Real.cos d.φc - Real.sin d.φc * (y.2 - d.φc) -
          (Real.cos d.φc / 2) * (y.2 - d.φc) ^ 2) := by
      rw [evalQuadBasis2D_def, hc0_0, hc0_1, hc0_2, hc0_3, hc0_4, hc0_5]; ring
    rw [heval, sigmaCoord_def, ← mul_sub, abs_mul]
    calc |K| * |Real.cos y.2 - (Real.cos d.φc - Real.sin d.φc * (y.2 - d.φc) -
            (Real.cos d.φc / 2) * (y.2 - d.φc) ^ 2)|
        ≤ |K| * ((1 / 6) * |y.2 - d.φc| ^ 3) :=
          mul_le_mul_of_nonneg_left (abs_cos_sub_quad_le d.φc y.2) (abs_nonneg K)
      _ ≤ |K| * ((1 / 6) * (2 * C0p * r) ^ 3) := by gcongr
      _ = B * r ^ 3 := by dsimp only [B]; ring
  let err : Fin 9 → ℝ := fun k ↦ u k -
    gauss2x2CellRule.applyOn (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0)
  have herr : ∀ k : Fin 9, |err k| ≤ B * r ^ 3 := fun k ↦ by
    dsimp only [err, u]; rw [← gauss2x2_applyOn_sub]
    refine abs_gauss2x2_applyOn_le _ _ fun l ↦ hpt_err _ ?_
    have hm1 := (gauss2x2_cellQuadPoint_mem_Icc (stencil9 d k) l).2
    have hst := (stencil9_center_diff d k).2.2
    have hc_dy := stencil9_phi_diff_le d k
    have htri := abs_add_le
      ((cellQuadPoint (stencil9 d k) gauss2x2CellRule l).2 - (stencil9 d k).φc)
      ((stencil9 d k).φc - d.φc)
    rw [sub_add_sub_cancel] at htri
    rw [hst] at hm1
    calc |(cellQuadPoint (stencil9 d k) gauss2x2CellRule l).2 - d.φc|
        ≤ d.dφ / 2 + d.dφ := htri.trans (add_le_add hm1 hc_dy)
      _ ≤ 2 * d.dφ := by linarith [d.hdφ]
      _ ≤ 2 * C0p * r := by linarith [hφHi']
  have hu_split : u = fun k ↦
      gauss2x2CellRule.applyOn (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0) + err k :=
    funext fun k ↦ by dsimp only [err]; ring
  obtain ⟨_, hmain⟩ := hcw d r c0 err hr hr1 hdθ1 hdφ1 hθLo hθHi' hφLo hφHi' hc0 herr
  rw [← hu_split] at hmain
  obtain ⟨hv, hdθ, hdφ⟩ := hmain x hx1 hx2
  dsimp only [τ]
  have hdy : |x.2 - d.φc| ≤ 2 * C0p * r := hx2.trans (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hq := hpt_err x hdy
    rw [abs_sub_comm (K * sigmaCoord x.2)] at hq
    exact (abs_sub_le _ (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 x) _).trans
      (by dsimp only [Kv, B] at hq ⊢; linarith [hv, hq])
  · have h0 : deriv (fun θ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 (θ', x.2)) x.1 = 0 := by
      rw [deriv_evalQuadBasis2D_theta, hc0_1, hc0_3, hc0_5]; ring
    rw [h0, sub_zero] at hdθ
    exact hdθ.trans (by dsimp only [Kd]; nlinarith [mul_nonneg (abs_nonneg K) (sq_nonneg C0p)])
  · have hder_q : deriv (fun φ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 (x.1, φ')) x.2 =
        K * (-(Real.sin d.φc + Real.cos d.φc * (x.2 - d.φc))) := by
      rw [deriv_evalQuadBasis2D_phi, hc0_2, hc0_4, hc0_5]; ring
    have hrem : |K * (-(Real.sin d.φc + Real.cos d.φc * (x.2 - d.φc))) - K * (-Real.sin x.2)| ≤
        |K| * 2 * C0p ^ 2 * r ^ 2 := by
      rw [show K * (-(Real.sin d.φc + Real.cos d.φc * (x.2 - d.φc))) - K * (-Real.sin x.2) =
        K * (Real.sin x.2 - (Real.sin d.φc + Real.cos d.φc * (x.2 - d.φc))) by ring, abs_mul]
      calc |K| * |Real.sin x.2 - (Real.sin d.φc + Real.cos d.φc * (x.2 - d.φc))|
          ≤ |K| * ((1 / 2) * |x.2 - d.φc| ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_sin_sub_affine_le d.φc x.2) (abs_nonneg K)
        _ ≤ |K| * ((1 / 2) * (2 * C0p * r) ^ 2) := by gcongr
        _ = |K| * 2 * C0p ^ 2 * r ^ 2 := by ring
    rw [hder_q] at hdφ
    exact (abs_sub_le _ (K * (-(Real.sin d.φc + Real.cos d.φc * (x.2 - d.φc)))) _).trans
      (by dsimp only [Kd]; linarith [hdφ, hrem])

end Papers.arxiv_2510_16002
