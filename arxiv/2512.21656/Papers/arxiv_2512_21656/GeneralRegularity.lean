module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Yu, Yashu Liu, Jiaxuan Li, Xin Li,
   Ye Ji, Chungang Zhu, "Regularity analysis and verification of Coons volume mappings",
   arXiv:2512.21656v1, https://arxiv.org/abs/2512.21656. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import PaperLib.NumericalAnalysis.Approximation.CoonsPatch
public import Papers.arxiv_2512_21656.Derivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# General Regularity Criteria for Coons Volume Mappings (Theorem 1, Corollaries 2 and 3)

Formalizes Section 2.2 (Eqs. (10)–(39)) of `arXiv:2512.21656v1`:
1. The maximum-norm bounds `ρ, h¹, h², h³, F, M` (Eqs. (10)–(13)) and **Theorem 1**:
   `det(φ₁, φ₂, φ₃) ≥ τ > 0` and `F^3 + 3 M F^2 + 3 F M^2 < τ` imply
   strict positivity of the Jacobian determinant across `[0, 1]^3` (`jacobianDet_pos_of_norm_bound`
   and `jacobianDet_pos_of_sup_bounds`).
2. Linear interpolation surfaces `A(v, w), B(v, w)` and deviation fields `Δ_δ, Δ_β` (Eqs. (21)–(22),
   (28)), auxiliary vectors `H₁, H₂, H₃` (Eq. (23)), and **Corollary 2**:
   opposite-face translations with `det(H₁, H₂, H₃) > τ > 0` imply regularity
   (`jacobianDet_pos_of_face_shifts`), together with a non-trivial curved-face translation witness.
3. Bilinear boundary Coons patches via `CoonsPatch.bilinear`, **Corollary 3 (repaired)**
   (`jacobianDet_pos_of_parallelepiped`), and a counterexample to the literal statement of
   Corollary 3 (`corollary2_literal_counterexample`).

## Main declarations

- `Papers.arxiv_2512_21656.blendDerivMax`, `Papers.arxiv_2512_21656.lambdaMax`,
  `Papers.arxiv_2512_21656.phiMax`
- `Papers.arxiv_2512_21656.jacobianDet_pos_of_norm_bound`,
  `Papers.arxiv_2512_21656.jacobianDet_pos_of_sup_bounds` (Theorem 1)
- `Papers.arxiv_2512_21656.linearInterpA`, `Papers.arxiv_2512_21656.linearInterpB`,
  `Papers.arxiv_2512_21656.deltaDeviation`, `Papers.arxiv_2512_21656.betaDeviation`,
  `Papers.arxiv_2512_21656.lambda1_eq_delta_sub_beta`
- `Papers.arxiv_2512_21656.H1`, `Papers.arxiv_2512_21656.H2`,
  `Papers.arxiv_2512_21656.H3`, `Papers.arxiv_2512_21656.jacobianDet_pos_of_face_shifts`
  (Corollary 2), `Papers.arxiv_2512_21656.curved_translation_coons_witness`
- `Papers.arxiv_2512_21656.bilinearPatch`, `Papers.arxiv_2512_21656.trilinearVolume`,
  `Papers.arxiv_2512_21656.jacobianDet_pos_of_parallelepiped` (Corollary 3, repaired),
  `Papers.arxiv_2512_21656.corollary2_literal_counterexample`

## Source correspondence

From `manuscript_elsevier.tex` (`arXiv:2512.21656v1`):
- Section 2.2: Eqs. (10)–(39),
  Theorem 1, Corollary 2,
  Corollary 3.

## Formalization Notes

See `README.md#formalization-notes` for:
1. Stray `= 0` typo in Eq. (15) (`F^3 + 3 M F^2 + 3 F M^2 = 0 < τ`), repaired to `< τ` as in the
   proof of Theorem 1 (`manuscript_elsevier.tex:475`).
2. Corollary 3 literal hypotheses allow non-parallelepiped / reversed-orientation configurations
   with vanishing or negative Jacobian determinant (`corollary2_literal_counterexample`), repaired
   under positively oriented parallelepiped hypotheses (`jacobianDet_pos_of_parallelepiped`).
-/

public section

namespace Papers.arxiv_2512_21656

/-- Maximum derivative magnitude `ρ = max_{t ∈ [0, 1]} |F₁'(t)|` (Eq. (10)). -/
noncomputable def blendDerivMax (B : BlendingPair) : ℝ :=
  sSup ((fun t ↦ |B.F₁' t|) '' Set.Icc (0 : ℝ) 1)

/-- Definitional formula for `blendDerivMax`. -/
theorem blendDerivMax_def (B : BlendingPair) :
    blendDerivMax B = sSup ((fun t ↦ |B.F₁' t|) '' Set.Icc (0 : ℝ) 1) := by rfl

/-- Product bound `h¹ = ρ · max_{(v, w) ∈ [0, 1]^2} ‖λ₁(v, w)‖` (Eq. (11a)). -/
noncomputable def lambdaBound1 (B : BlendingPair) (S : BoundarySurfaces) : ℝ :=
  blendDerivMax B *
    sSup ((fun p : ℝ × ℝ ↦ ‖lambda1 B S p.1 p.2‖) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))

/-- Definitional formula for `lambdaBound1`. -/
theorem lambdaBound1_def (B : BlendingPair) (S : BoundarySurfaces) :
    lambdaBound1 B S =
      blendDerivMax B *
        sSup ((fun p : ℝ × ℝ ↦ ‖lambda1 B S p.1 p.2‖) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by rfl

/-- Product bound `h² = ρ · max_{(u, w) ∈ [0, 1]^2} ‖λ₂(u, w)‖` (Eq. (11b)). -/
noncomputable def lambdaBound2 (B : BlendingPair) (S : BoundarySurfaces) : ℝ :=
  blendDerivMax B *
    sSup ((fun p : ℝ × ℝ ↦ ‖lambda2 B S p.1 p.2‖) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))

/-- Definitional formula for `lambdaBound2`. -/
theorem lambdaBound2_def (B : BlendingPair) (S : BoundarySurfaces) :
    lambdaBound2 B S =
      blendDerivMax B *
        sSup ((fun p : ℝ × ℝ ↦ ‖lambda2 B S p.1 p.2‖) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by rfl

/-- Product bound `h³ = ρ · max_{(u, v) ∈ [0, 1]^2} ‖λ₃(u, v)‖` (Eq. (11c)). -/
noncomputable def lambdaBound3 (B : BlendingPair) (S : BoundarySurfaces) : ℝ :=
  blendDerivMax B *
    sSup ((fun p : ℝ × ℝ ↦ ‖lambda3 B S p.1 p.2‖) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))

/-- Definitional formula for `lambdaBound3`. -/
theorem lambdaBound3_def (B : BlendingPair) (S : BoundarySurfaces) :
    lambdaBound3 B S =
      blendDerivMax B *
        sSup ((fun p : ℝ × ℝ ↦ ‖lambda3 B S p.1 p.2‖) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by rfl

/-- Combined deviation norm bound `F = max {h¹, h², h³}` (Eq. (12)). -/
noncomputable def lambdaMax (B : BlendingPair) (S : BoundarySurfaces) : ℝ :=
  max (lambdaBound1 B S) (max (lambdaBound2 B S) (lambdaBound3 B S))

/-- Definitional formula for `lambdaMax`. -/
theorem lambdaMax_def (B : BlendingPair) (S : BoundarySurfaces) :
    lambdaMax B S = max (lambdaBound1 B S) (max (lambdaBound2 B S) (lambdaBound3 B S)) := by rfl

/-- Combined boundary-tangent norm bound `M = max {max ‖φ₁‖, max ‖φ₂‖, max ‖φ₃‖}` on `[0, 1]^3`
(Eq. (13)). -/
noncomputable def phiMax (B : BlendingPair)
    (dS₁u dS₂u dS₃u dS₄u dS₁v dS₂v dS₅v dS₆v dS₃w dS₄w dS₅w dS₆w : ℝ → ℝ → Vec3) : ℝ :=
  let cube := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  max (sSup ((fun p : ℝ × ℝ × ℝ ↦ ‖phi1 B dS₁u dS₂u dS₃u dS₄u p.1 p.2.1 p.2.2‖) '' cube))
    (max (sSup ((fun p : ℝ × ℝ × ℝ ↦ ‖phi2 B dS₁v dS₂v dS₅v dS₆v p.1 p.2.1 p.2.2‖) '' cube))
         (sSup ((fun p : ℝ × ℝ × ℝ ↦ ‖phi3 B dS₃w dS₄w dS₅w dS₆w p.1 p.2.1 p.2.2‖) '' cube)))

/-- Definitional formula for `phiMax`. -/
theorem phiMax_def (B : BlendingPair)
    (dS₁u dS₂u dS₃u dS₄u dS₁v dS₂v dS₅v dS₆v dS₃w dS₄w dS₅w dS₆w : ℝ → ℝ → Vec3) :
    phiMax B dS₁u dS₂u dS₃u dS₄u dS₁v dS₂v dS₅v dS₆v dS₃w dS₄w dS₅w dS₆w =
      let cube := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      max (sSup ((fun p : ℝ × ℝ × ℝ ↦ ‖phi1 B dS₁u dS₂u dS₃u dS₄u p.1 p.2.1 p.2.2‖) '' cube))
        (max (sSup ((fun p : ℝ × ℝ × ℝ ↦ ‖phi2 B dS₁v dS₂v dS₅v dS₆v p.1 p.2.1 p.2.2‖) '' cube))
             (sSup ((fun p : ℝ × ℝ × ℝ ↦ ‖phi3 B dS₃w dS₄w dS₅w dS₆w p.1 p.2.1 p.2.2‖) '' cube))) :=
  by rfl

/-- **Theorem 1**: General sufficient condition for the regularity of a Coons
volume mapping. If on `[0, 1]^3`, `∂_u T = F₁'(u) λ₁ + φ₁`, `∂_v T = F₁'(v) λ₂ + φ₂`,
`∂_w T = F₁'(w) λ₃ + φ₃` with `|F₁'(t)| * ‖λ_i‖ ≤ F`, `‖φ_i‖ ≤ M`, `det(φ₁, φ₂, φ₃) ≥ τ > 0`, and
`F^3 + 3 M F^2 + 3 F M^2 < τ`, then `det(∂_u T, ∂_v T, ∂_w T) > 0` everywhere on `[0, 1]^3`. -/
theorem jacobianDet_pos_of_norm_bound
    (B : BlendingPair) (S : BoundarySurfaces)
    (dS₁u dS₂u dS₃u dS₄u dS₁v dS₂v dS₅v dS₆v dS₃w dS₄w dS₅w dS₆w : ℝ → ℝ → Vec3)
    {F M τ : ℝ} (hF0 : 0 ≤ F) (hM0 : 0 ≤ M)
    (hderiv_u : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      HasDerivAt (fun x ↦ coonsMap B S x v w)
        (B.F₁' u • lambda1 B S v w + phi1 B dS₁u dS₂u dS₃u dS₄u u v w) u)
    (hderiv_v : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      HasDerivAt (fun y ↦ coonsMap B S u y w)
        (B.F₁' v • lambda2 B S u w + phi2 B dS₁v dS₂v dS₅v dS₆v u v w) v)
    (hderiv_w : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      HasDerivAt (fun z ↦ coonsMap B S u v z)
        (B.F₁' w • lambda3 B S u v + phi3 B dS₃w dS₄w dS₅w dS₆w u v w) w)
    (hlam1 : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      |B.F₁' u| * ‖lambda1 B S v w‖ ≤ F)
    (hlam2 : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      |B.F₁' v| * ‖lambda2 B S u w‖ ≤ F)
    (hlam3 : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      |B.F₁' w| * ‖lambda3 B S u v‖ ≤ F)
    (hphi1 : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      ‖phi1 B dS₁u dS₂u dS₃u dS₄u u v w‖ ≤ M)
    (hphi2 : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      ‖phi2 B dS₁v dS₂v dS₅v dS₆v u v w‖ ≤ M)
    (hphi3 : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      ‖phi3 B dS₃w dS₄w dS₅w dS₆w u v w‖ ≤ M)
    (hdet : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      τ ≤ det3 (phi1 B dS₁u dS₂u dS₃u dS₄u u v w)
        (phi2 B dS₁v dS₂v dS₅v dS₆v u v w)
        (phi3 B dS₃w dS₄w dS₅w dS₆w u v w))
    (hineq : F ^ 3 + 3 * M * F ^ 2 + 3 * F * M ^ 2 < τ)
    {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < jacobianDet (coonsMap B S) u v w := by
  rw [jacobianDet_def,
    (hderiv_u u v w hu0 hu1 hv0 hv1 hw0 hw1).deriv,
    (hderiv_v u v w hu0 hu1 hv0 hv1 hw0 hw1).deriv,
    (hderiv_w u v w hu0 hu1 hv0 hv1 hw0 hw1).deriv]
  set a₁ := B.F₁' u • lambda1 B S v w
  set a₂ := B.F₁' v • lambda2 B S u w
  set a₃ := B.F₁' w • lambda3 B S u v
  set p₁ := phi1 B dS₁u dS₂u dS₃u dS₄u u v w
  set p₂ := phi2 B dS₁v dS₂v dS₅v dS₆v u v w
  set p₃ := phi3 B dS₃w dS₄w dS₅w dS₆w u v w
  have ha₁ : ‖a₁‖ ≤ F := by
    rw [norm_smul, Real.norm_eq_abs]; exact hlam1 u v w hu0 hu1 hv0 hv1 hw0 hw1
  have ha₂ : ‖a₂‖ ≤ F := by
    rw [norm_smul, Real.norm_eq_abs]; exact hlam2 u v w hu0 hu1 hv0 hv1 hw0 hw1
  have ha₃ : ‖a₃‖ ≤ F := by
    rw [norm_smul, Real.norm_eq_abs]; exact hlam3 u v w hu0 hu1 hv0 hv1 hw0 hw1
  have hp₁ : ‖p₁‖ ≤ M := hphi1 u v w hu0 hu1 hv0 hv1 hw0 hw1
  have hp₂ : ‖p₂‖ ≤ M := hphi2 u v w hu0 hu1 hv0 hv1 hw0 hw1
  have hp₃ : ‖p₃‖ ≤ M := hphi3 u v w hu0 hu1 hv0 hv1 hw0 hw1
  have hexpand : det3 (a₁ + p₁) (a₂ + p₂) (a₃ + p₃) =
      det3 a₁ a₂ a₃ + det3 a₁ a₂ p₃ + det3 a₁ p₂ a₃ + det3 a₁ p₂ p₃ +
      det3 p₁ a₂ a₃ + det3 p₁ p₂ a₃ + det3 p₁ a₂ p₃ + det3 p₁ p₂ p₃ := by
    simp only [det3_add_left, det3_add_mid, det3_add_right]; ring
  rw [hexpand]
  have hb : ∀ (x y z : Vec3) {bx by_ bz : ℝ}, 0 ≤ bx → 0 ≤ by_ → 0 ≤ bz →
      ‖x‖ ≤ bx → ‖y‖ ≤ by_ → ‖z‖ ≤ bz → -(bx * by_ * bz) ≤ det3 x y z := by
    intro x y z bx by_ bz hbx hby hbz hx hy hz
    have h1 : |det3 x y z| ≤ bx * by_ * bz :=
      (det3_abs_le_mul_norm x y z).trans
        (mul_le_mul (mul_le_mul hx hy (norm_nonneg _) hbx) hz (norm_nonneg _) (by positivity))
    exact neg_le_of_abs_le h1
  have h1 := hb a₁ a₂ a₃ hF0 hF0 hF0 ha₁ ha₂ ha₃
  have h2 := hb a₁ a₂ p₃ hF0 hF0 hM0 ha₁ ha₂ hp₃
  have h3 := hb a₁ p₂ a₃ hF0 hM0 hF0 ha₁ hp₂ ha₃
  have h4 := hb a₁ p₂ p₃ hF0 hM0 hM0 ha₁ hp₂ hp₃
  have h5 := hb p₁ a₂ a₃ hM0 hF0 hF0 hp₁ ha₂ ha₃
  have h6 := hb p₁ p₂ a₃ hM0 hM0 hF0 hp₁ hp₂ ha₃
  have h7 := hb p₁ a₂ p₃ hM0 hF0 hM0 hp₁ ha₂ hp₃
  have h8 : τ ≤ det3 p₁ p₂ p₃ := hdet u v w hu0 hu1 hv0 hv1 hw0 hw1
  linarith

/-- **Theorem 1 (supremum-norm formulation)**: When `F₁'`, `λ₁, λ₂, λ₃`, and
`φ₁, φ₂, φ₃` are continuous on `[0, 1]`, `[0, 1]^2`, and `[0, 1]^3`, the supremum constants
`F = lambdaMax B S` and `M = phiMax B ...` satisfy `F^3 + 3 M F^2 + 3 F M^2 < τ → J > 0`. -/
theorem jacobianDet_pos_of_sup_bounds
    (B : BlendingPair) (S : BoundarySurfaces)
    (dS₁u dS₂u dS₃u dS₄u dS₁v dS₂v dS₅v dS₆v dS₃w dS₄w dS₅w dS₆w : ℝ → ℝ → Vec3)
    {τ : ℝ}
    (hcont_F₁' : ContinuousOn B.F₁' (Set.Icc 0 1))
    (hcont_lam1 : ContinuousOn (fun p : ℝ × ℝ ↦ lambda1 B S p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hcont_lam2 : ContinuousOn (fun p : ℝ × ℝ ↦ lambda2 B S p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hcont_lam3 : ContinuousOn (fun p : ℝ × ℝ ↦ lambda3 B S p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hcont_phi1 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ phi1 B dS₁u dS₂u dS₃u dS₄u p.1 p.2.1 p.2.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hcont_phi2 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ phi2 B dS₁v dS₂v dS₅v dS₆v p.1 p.2.1 p.2.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hcont_phi3 : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ phi3 B dS₃w dS₄w dS₅w dS₆w p.1 p.2.1 p.2.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hderiv_u : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      HasDerivAt (fun x ↦ coonsMap B S x v w)
        (B.F₁' u • lambda1 B S v w + phi1 B dS₁u dS₂u dS₃u dS₄u u v w) u)
    (hderiv_v : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      HasDerivAt (fun y ↦ coonsMap B S u y w)
        (B.F₁' v • lambda2 B S u w + phi2 B dS₁v dS₂v dS₅v dS₆v u v w) v)
    (hderiv_w : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      HasDerivAt (fun z ↦ coonsMap B S u v z)
        (B.F₁' w • lambda3 B S u v + phi3 B dS₃w dS₄w dS₅w dS₆w u v w) w)
    (hdet : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      τ ≤ det3 (phi1 B dS₁u dS₂u dS₃u dS₄u u v w)
        (phi2 B dS₁v dS₂v dS₅v dS₆v u v w)
        (phi3 B dS₃w dS₄w dS₅w dS₆w u v w))
    (hineq : (lambdaMax B S) ^ 3 +
        3 * (phiMax B dS₁u dS₂u dS₃u dS₄u dS₁v dS₂v dS₅v dS₆v dS₃w dS₄w dS₅w dS₆w) *
          (lambdaMax B S) ^ 2 +
        3 * (lambdaMax B S) *
          (phiMax B dS₁u dS₂u dS₃u dS₄u dS₁v dS₂v dS₅v dS₆v dS₃w dS₄w dS₅w dS₆w) ^ 2 < τ)
    {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < jacobianDet (coonsMap B S) u v w := by
  have hI : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hSq : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := hI.prod hI
  have hCube : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hI.prod hSq
  have hρ_bdd : BddAbove ((fun t ↦ |B.F₁' t|) '' Set.Icc (0 : ℝ) 1) :=
    (hI.image_of_continuousOn hcont_F₁'.norm).bddAbove
  have hρ_nn : 0 ≤ blendDerivMax B :=
    le_trans (abs_nonneg _) (le_csSup hρ_bdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hρ_le : ∀ t, 0 ≤ t → t ≤ 1 → |B.F₁' t| ≤ blendDerivMax B := fun t ht0 ht1 ↦
    le_csSup hρ_bdd ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hsup_sq : ∀ (g : ℝ × ℝ → Vec3), ContinuousOn g (Set.Icc 0 1 ×ˢ Set.Icc 0 1) →
      (∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        ‖g (x, y)‖ ≤ sSup ((fun p : ℝ × ℝ ↦ ‖g p‖) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1))) ∧
      0 ≤ sSup ((fun p : ℝ × ℝ ↦ ‖g p‖) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) := by
    intro g hg
    have hbdd : BddAbove ((fun p : ℝ × ℝ ↦ ‖g p‖) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :=
      (hSq.image_of_continuousOn hg.norm).bddAbove
    refine ⟨fun x y hx0 hx1 hy0 hy1 ↦
      le_csSup hbdd ⟨(x, y), ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, rfl⟩, ?_⟩
    exact le_trans (norm_nonneg _)
      (le_csSup hbdd ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩)
  obtain ⟨hl1_le, hl1_nn⟩ := hsup_sq _ hcont_lam1
  obtain ⟨hl2_le, _⟩ := hsup_sq _ hcont_lam2
  obtain ⟨hl3_le, _⟩ := hsup_sq _ hcont_lam3
  have hsup_cube : ∀ (g : ℝ × ℝ × ℝ → Vec3),
      ContinuousOn g (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1) →
      (∀ x y z, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
        ‖g (x, y, z)‖ ≤ sSup ((fun p : ℝ × ℝ × ℝ ↦ ‖g p‖) ''
          (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1))) ∧
      0 ≤ sSup ((fun p : ℝ × ℝ × ℝ ↦ ‖g p‖) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1)) := by
    intro g hg
    have hbdd : BddAbove ((fun p : ℝ × ℝ × ℝ ↦ ‖g p‖) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :=
      (hCube.image_of_continuousOn hg.norm).bddAbove
    refine ⟨fun x y z hx0 hx1 hy0 hy1 hz0 hz1 ↦
      le_csSup hbdd ⟨(x, y, z), ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨hz0, hz1⟩⟩, rfl⟩, ?_⟩
    exact le_trans (norm_nonneg _)
      (le_csSup hbdd ⟨(0, 0, 0),
        ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩)
  obtain ⟨hp1_le, hp1_nn⟩ := hsup_cube _ hcont_phi1
  obtain ⟨hp2_le, _⟩ := hsup_cube _ hcont_phi2
  obtain ⟨hp3_le, _⟩ := hsup_cube _ hcont_phi3
  have hF0 : 0 ≤ lambdaMax B S :=
    le_trans (mul_nonneg hρ_nn hl1_nn) (le_max_left _ _)
  have hM0 : 0 ≤ phiMax B dS₁u dS₂u dS₃u dS₄u dS₁v dS₂v dS₅v dS₆v dS₃w dS₄w dS₅w dS₆w :=
    le_trans hp1_nn (le_max_left _ _)
  refine jacobianDet_pos_of_norm_bound B S
    dS₁u dS₂u dS₃u dS₄u dS₁v dS₂v dS₅v dS₆v dS₃w dS₄w dS₅w dS₆w
    hF0 hM0 hderiv_u hderiv_v hderiv_w ?_ ?_ ?_ ?_ ?_ ?_ hdet hineq hu0 hu1 hv0 hv1 hw0 hw1
  · intro x y z hx0 hx1 hy0 hy1 hz0 hz1
    exact (mul_le_mul (hρ_le x hx0 hx1) (hl1_le y z hy0 hy1 hz0 hz1)
      (norm_nonneg _) hρ_nn).trans (le_max_left _ _)
  · intro x y z hx0 hx1 hy0 hy1 hz0 hz1
    exact (mul_le_mul (hρ_le y hy0 hy1) (hl2_le x z hx0 hx1 hz0 hz1)
      (norm_nonneg _) hρ_nn).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro x y z hx0 hx1 hy0 hy1 hz0 hz1
    exact (mul_le_mul (hρ_le z hz0 hz1) (hl3_le x y hx0 hx1 hy0 hy1)
      (norm_nonneg _) hρ_nn).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro x y z hx0 hx1 hy0 hy1 hz0 hz1
    exact (hp1_le x y z hx0 hx1 hy0 hy1 hz0 hz1).trans (le_max_left _ _)
  · intro x y z hx0 hx1 hy0 hy1 hz0 hz1
    exact (hp2_le x y z hx0 hx1 hy0 hy1 hz0 hz1).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro x y z hx0 hx1 hy0 hy1 hz0 hz1
    exact (hp3_le x y z hx0 hx1 hy0 hy1 hz0 hz1).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Ruled interpolation surface `A(v, w) = F₀(v) T(1, 0, w) + F₁(v) T(1, 1, w)` (Eq. (21a)). -/
def linearInterpA (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) : Vec3 :=
  B.F₀ v • S.S₅ 0 w + B.F₁ v • S.S₅ 1 w

/-- Definitional formula for `linearInterpA`. -/
theorem linearInterpA_def (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) :
    linearInterpA B S v w = B.F₀ v • S.S₅ 0 w + B.F₁ v • S.S₅ 1 w := by rfl

/-- Ruled interpolation surface `B(v, w) = F₀(v) T(0, 0, w) + F₁(v) T(0, 1, w)` (Eq. (21b)). -/
def linearInterpB (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) : Vec3 :=
  B.F₀ v • S.S₆ 0 w + B.F₁ v • S.S₆ 1 w

/-- Definitional formula for `linearInterpB`. -/
theorem linearInterpB_def (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) :
    linearInterpB B S v w = B.F₀ v • S.S₆ 0 w + B.F₁ v • S.S₆ 1 w := by rfl

/-- Deviation surface `Δ_δ(v, w) = S₅(v, w) - A(v, w)` (Eq. (22a)). -/
def deltaDeviation (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) : Vec3 :=
  S.S₅ v w - linearInterpA B S v w

/-- Definitional formula for `deltaDeviation`. -/
theorem deltaDeviation_def (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) :
    deltaDeviation B S v w = S.S₅ v w - linearInterpA B S v w := by rfl

/-- Deviation surface `Δ_β(v, w) = S₆(v, w) - B(v, w)` (Eq. (22b)). -/
def betaDeviation (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) : Vec3 :=
  S.S₆ v w - linearInterpB B S v w

/-- Definitional formula for `betaDeviation`. -/
theorem betaDeviation_def (B : BlendingPair) (S : BoundarySurfaces) (v w : ℝ) :
    betaDeviation B S v w = S.S₆ v w - linearInterpB B S v w := by rfl

/-- Identity Eq. (28): `λ₁(v, w) = Δ_δ(v, w) - Δ_β(v, w)` when `S₁` and `S₂` are ruled in `u`
along `u ∈ [0, 1]` (or in general on opposite-face translations). -/
theorem lambda1_eq_delta_sub_beta_of_ruled (B : BlendingPair) (S : BoundarySurfaces)
    (hS₁ : ∀ v, S.S₁ 0 v - S.S₁ 1 v =
      B.F₀ v • (S.S₁ 0 0 - S.S₁ 1 0) + B.F₁ v • (S.S₁ 0 1 - S.S₁ 1 1))
    (hS₂ : ∀ v, S.S₂ 0 v - S.S₂ 1 v =
      B.F₀ v • (S.S₂ 0 0 - S.S₂ 1 0) + B.F₁ v • (S.S₂ 0 1 - S.S₂ 1 1))
    (v w : ℝ) :
    lambda1 B S v w = deltaDeviation B S v w - betaDeviation B S v w := by
  rw [lambda1_def, deltaDeviation, betaDeviation, linearInterpA, linearInterpB,
    ← S.compat_S₃_S₆, ← S.compat_S₃_S₅, ← S.compat_S₄_S₆, ← S.compat_S₄_S₅,
    hS₁ v, hS₂ v]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Auxiliary vector `H₁` from Eq. (23a) for opposite-face translations. -/
def H1 (dS₁u dS₃u : ℝ → ℝ → Vec3) (u v w : ℝ) : Vec3 :=
  dS₃u u w + dS₁u u v - dS₁u u 0

/-- Definitional formula for `H1`. -/
theorem H1_def (dS₁u dS₃u : ℝ → ℝ → Vec3) (u v w : ℝ) :
    H1 dS₁u dS₃u u v w = dS₃u u w + dS₁u u v - dS₁u u 0 := by rfl

/-- Auxiliary vector `H₂` from Eq. (23b) for opposite-face translations. -/
def H2 (dS₁v dS₆v : ℝ → ℝ → Vec3) (u v w : ℝ) : Vec3 :=
  dS₁v u v + dS₆v v w - dS₁v 0 v

/-- Definitional formula for `H2`. -/
theorem H2_def (dS₁v dS₆v : ℝ → ℝ → Vec3) (u v w : ℝ) :
    H2 dS₁v dS₆v u v w = dS₁v u v + dS₆v v w - dS₁v 0 v := by rfl

/-- Auxiliary vector `H₃` from Eq. (23c) for opposite-face translations. -/
def H3 (dS₃w dS₆w : ℝ → ℝ → Vec3) (u v w : ℝ) : Vec3 :=
  dS₆w v w + dS₃w u w - dS₃w 0 w

/-- Definitional formula for `H3`. -/
theorem H3_def (dS₃w dS₆w : ℝ → ℝ → Vec3) (u v w : ℝ) :
    H3 dS₃w dS₆w u v w = dS₆w v w + dS₃w u w - dS₃w 0 w := by rfl

/-- When opposite boundary faces are constant translations (`S₅ = S₆ + w₁`, `S₄ = S₃ + w₂`,
`S₂ = S₁ + w₃`), the deviation vector fields `λ₁, λ₂, λ₃` vanish identically. -/
theorem lambda_eq_zero_of_face_shifts (B : BlendingPair) (S : BoundarySurfaces)
    (w₁ w₂ w₃ : Vec3)
    (hshift1 : ∀ v w, S.S₅ v w = S.S₆ v w + w₁)
    (hshift2 : ∀ u w, S.S₄ u w = S.S₃ u w + w₂)
    (hshift3 : ∀ u v, S.S₂ u v = S.S₁ u v + w₃) (u v w : ℝ) :
    lambda1 B S v w = 0 ∧ lambda2 B S u w = 0 ∧ lambda3 B S u v = 0 := by
  have h1 : lambda1 B S v w = 0 := by
    have hs3 : S.S₃ 0 w - S.S₃ 1 w = -w₁ := by
      rw [S.compat_S₃_S₆, S.compat_S₃_S₅, hshift1]; abel
    have hs4 : S.S₄ 0 w - S.S₄ 1 w = -w₁ := by
      rw [S.compat_S₄_S₆, S.compat_S₄_S₅, hshift1]; abel
    have hs1 : ∀ y, S.S₁ 0 y - S.S₁ 1 y = -w₁ := fun y ↦ by
      rw [S.compat_S₁_S₆, S.compat_S₁_S₅, hshift1]; abel
    have hs2 : ∀ y, S.S₂ 0 y - S.S₂ 1 y = -w₁ := fun y ↦ by
      rw [S.compat_S₂_S₆, S.compat_S₂_S₅, hshift1]; abel
    have hs56 : S.S₅ v w - S.S₆ v w = w₁ := by rw [hshift1]; abel
    rw [lambda1_def, hs56, hs3, hs4, hs1 v, hs2 v, hs1 0, hs1 1, hs2 0, hs2 1]
    ext i
    simp only [B.F₀_eq_one_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      PiLp.zero_apply, smul_eq_mul]
    ring
  have h2 : lambda2 B S u w = 0 := by
    have hs34 : S.S₄ u w - S.S₃ u w = w₂ := by rw [hshift2]; abel
    have hs34_0 : S.S₃ 0 w - S.S₄ 0 w = -w₂ := by rw [hshift2]; abel
    have hs34_1 : S.S₃ 1 w - S.S₄ 1 w = -w₂ := by rw [hshift2]; abel
    have hs1 : ∀ x, S.S₁ x 0 - S.S₁ x 1 = -w₂ := fun x ↦ by
      rw [S.compat_S₁_S₃, S.compat_S₁_S₄, hshift2]; abel
    have hs2 : ∀ x, S.S₂ x 0 - S.S₂ x 1 = -w₂ := fun x ↦ by
      rw [S.compat_S₂_S₃, S.compat_S₂_S₄, hshift2]; abel
    rw [lambda2_def, hs34, hs34_0, hs34_1, hs1 u, hs2 u, hs1 0, hs1 1, hs2 0, hs2 1]
    ext i
    simp only [B.F₀_eq_one_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      PiLp.zero_apply, smul_eq_mul]
    ring
  have h3 : lambda3 B S u v = 0 := by
    have hs12 : ∀ x y, S.S₁ x y - S.S₂ x y = -w₃ := fun x y ↦ by rw [hshift3]; abel
    have hs21 : S.S₂ u v - S.S₁ u v = w₃ := by rw [hshift3]; abel
    rw [lambda3_def, hs21, hs12 0 v, hs12 1 v, hs12 u 0, hs12 u 1, hs12 0 0, hs12 1 0, hs12 0 1,
      hs12 1 1]
    ext i
    simp only [B.F₀_eq_one_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      PiLp.zero_apply, smul_eq_mul]
    ring
  exact ⟨h1, h2, h3⟩

/-- **Corollary 2**: If opposite boundary faces are constant translations
`S₅ = S₆ + w₁`, `S₄ = S₃ + w₂`, `S₂ = S₁ + w₃` with non-intersecting opposite-face images, and
the auxiliary tangent vectors `H₁, H₂, H₃` satisfy `det(H₁, H₂, H₃) > τ > 0` on `[0, 1]^3`, then
the Coons volume mapping is regular on `[0, 1]^3`. -/
theorem jacobianDet_pos_of_face_shifts
    (B : BlendingPair) (S : BoundarySurfaces) (w₁ w₂ w₃ : Vec3)
    (dS₁u dS₃u dS₁v dS₆v dS₃w dS₆w : ℝ → ℝ → Vec3) {τ : ℝ} (hτ : 0 < τ)
    (hshift1 : ∀ v w, S.S₅ v w = S.S₆ v w + w₁)
    (hshift2 : ∀ u w, S.S₄ u w = S.S₃ u w + w₂)
    (hshift3 : ∀ u v, S.S₂ u v = S.S₁ u v + w₃)
    (_hdisj1 : Disjoint
      ((Function.uncurry S.S₅) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
      ((Function.uncurry S.S₆) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)))
    (_hdisj2 : Disjoint
      ((Function.uncurry S.S₃) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
      ((Function.uncurry S.S₄) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)))
    (_hdisj3 : Disjoint
      ((Function.uncurry S.S₁) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
      ((Function.uncurry S.S₂) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)))
    (hS₁u : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → HasDerivAt (fun x ↦ S.S₁ x v) (dS₁u u v) u)
    (hS₃u : ∀ u w, 0 ≤ u → u ≤ 1 → 0 ≤ w → w ≤ 1 → HasDerivAt (fun x ↦ S.S₃ x w) (dS₃u u w) u)
    (hS₁v : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → HasDerivAt (fun y ↦ S.S₁ u y) (dS₁v u v) v)
    (hS₆v : ∀ v w, 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 → HasDerivAt (fun y ↦ S.S₆ y w) (dS₆v v w) v)
    (hS₃w : ∀ u w, 0 ≤ u → u ≤ 1 → 0 ≤ w → w ≤ 1 → HasDerivAt (fun z ↦ S.S₃ u z) (dS₃w u w) w)
    (hS₆w : ∀ v w, 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 → HasDerivAt (fun z ↦ S.S₆ v z) (dS₆w v w) w)
    (hdetH : ∀ u v w, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      τ < det3 (H1 dS₁u dS₃u u v w) (H2 dS₁v dS₆v u v w) (H3 dS₃w dS₆w u v w))
    {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < jacobianDet (coonsMap B S) u v w := by
  have hS₂u : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      HasDerivAt (fun t ↦ S.S₂ t y) (dS₁u x y) x := fun x y hx0 hx1 hy0 hy1 ↦ by
    have hfun : (fun t ↦ S.S₂ t y) = fun t ↦ S.S₁ t y + w₃ := funext fun t ↦ hshift3 t y
    rw [hfun]; exact (hS₁u x y hx0 hx1 hy0 hy1).add_const w₃
  have hS₄u : ∀ x z, 0 ≤ x → x ≤ 1 → 0 ≤ z → z ≤ 1 →
      HasDerivAt (fun t ↦ S.S₄ t z) (dS₃u x z) x := fun x z hx0 hx1 hz0 hz1 ↦ by
    have hfun : (fun t ↦ S.S₄ t z) = fun t ↦ S.S₃ t z + w₂ := funext fun t ↦ hshift2 t z
    rw [hfun]; exact (hS₃u x z hx0 hx1 hz0 hz1).add_const w₂
  have hS₂v : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      HasDerivAt (fun t ↦ S.S₂ x t) (dS₁v x y) y := fun x y hx0 hx1 hy0 hy1 ↦ by
    have hfun : (fun t ↦ S.S₂ x t) = fun t ↦ S.S₁ x t + w₃ := funext fun t ↦ hshift3 x t
    rw [hfun]; exact (hS₁v x y hx0 hx1 hy0 hy1).add_const w₃
  have hS₅v : ∀ y z, 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      HasDerivAt (fun t ↦ S.S₅ t z) (dS₆v y z) y := fun y z hy0 hy1 hz0 hz1 ↦ by
    have hfun : (fun t ↦ S.S₅ t z) = fun t ↦ S.S₆ t z + w₁ := funext fun t ↦ hshift1 t z
    rw [hfun]; exact (hS₆v y z hy0 hy1 hz0 hz1).add_const w₁
  have hS₄w : ∀ x z, 0 ≤ x → x ≤ 1 → 0 ≤ z → z ≤ 1 →
      HasDerivAt (fun t ↦ S.S₄ x t) (dS₃w x z) z := fun x z hx0 hx1 hz0 hz1 ↦ by
    have hfun : (fun t ↦ S.S₄ x t) = fun t ↦ S.S₃ x t + w₂ := funext fun t ↦ hshift2 x t
    rw [hfun]; exact (hS₃w x z hx0 hx1 hz0 hz1).add_const w₂
  have hS₅w : ∀ y z, 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      HasDerivAt (fun t ↦ S.S₅ y t) (dS₆w y z) z := fun y z hy0 hy1 hz0 hz1 ↦ by
    have hfun : (fun t ↦ S.S₅ y t) = fun t ↦ S.S₆ y t + w₁ := funext fun t ↦ hshift1 y t
    rw [hfun]; exact (hS₆w y z hy0 hy1 hz0 hz1).add_const w₁
  have hS₁u_edge : dS₁u u 1 = dS₁u u 0 := by
    have hfun : (fun t ↦ S.S₁ t 1) = fun t ↦ S.S₁ t 0 + w₂ := funext fun t ↦ by
      rw [S.compat_S₁_S₄, S.compat_S₁_S₃, hshift2]
    have h1 := hS₁u u 1 hu0 hu1 zero_le_one le_rfl
    have h0 := (hS₁u u 0 hu0 hu1 le_rfl zero_le_one).add_const w₂
    rw [hfun] at h1
    exact h1.unique h0
  have hS₁v_edge : dS₁v 1 v = dS₁v 0 v := by
    have hfun : (fun t ↦ S.S₁ 1 t) = fun t ↦ S.S₁ 0 t + w₁ := funext fun t ↦ by
      rw [S.compat_S₁_S₅, S.compat_S₁_S₆, hshift1]
    have h1 := hS₁v 1 v zero_le_one le_rfl hv0 hv1
    have h0 := (hS₁v 0 v le_rfl zero_le_one hv0 hv1).add_const w₁
    rw [hfun] at h1
    exact h1.unique h0
  have hS₃w_edge : dS₃w 1 w = dS₃w 0 w := by
    have hfun : (fun t ↦ S.S₃ 1 t) = fun t ↦ S.S₃ 0 t + w₁ := funext fun t ↦ by
      rw [S.compat_S₃_S₅, S.compat_S₃_S₆, hshift1]
    have h1 := hS₃w 1 w zero_le_one le_rfl hw0 hw1
    have h0 := (hS₃w 0 w le_rfl zero_le_one hw0 hw1).add_const w₁
    rw [hfun] at h1
    exact h1.unique h0
  have hphi1_eq : phi1 B dS₁u dS₁u dS₃u dS₃u u v w = H1 dS₁u dS₃u u v w := by
    rw [phi1_def, H1, hS₁u_edge]
    ext i
    simp only [B.F₀_eq_one_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hphi2_eq : phi2 B dS₁v dS₁v dS₆v dS₆v u v w = H2 dS₁v dS₆v u v w := by
    rw [phi2_def, H2, hS₁v_edge]
    ext i
    simp only [B.F₀_eq_one_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hphi3_eq : phi3 B dS₃w dS₃w dS₆w dS₆w u v w = H3 dS₃w dS₆w u v w := by
    rw [phi3_def, H3, hS₃w_edge]
    ext i
    simp only [B.F₀_eq_one_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hlam := lambda_eq_zero_of_face_shifts B S w₁ w₂ w₃ hshift1 hshift2 hshift3 u v w
  have hdu := hasDerivAt_coonsMap_u B S dS₁u dS₁u dS₃u dS₃u u v w
    (hS₁u u v hu0 hu1 hv0 hv1) (hS₂u u v hu0 hu1 hv0 hv1)
    (hS₃u u w hu0 hu1 hw0 hw1) (hS₄u u w hu0 hu1 hw0 hw1)
    (hS₁u u 0 hu0 hu1 le_rfl zero_le_one) (hS₁u u 1 hu0 hu1 zero_le_one le_rfl)
    (hS₂u u 0 hu0 hu1 le_rfl zero_le_one) (hS₂u u 1 hu0 hu1 zero_le_one le_rfl)
  have hdv := hasDerivAt_coonsMap_v B S dS₁v dS₁v dS₆v dS₆v u v w
    (hS₁v u v hu0 hu1 hv0 hv1) (hS₂v u v hu0 hu1 hv0 hv1)
    (hS₅v v w hv0 hv1 hw0 hw1) (hS₆v v w hv0 hv1 hw0 hw1)
    (hS₁v 0 v le_rfl zero_le_one hv0 hv1) (hS₁v 1 v zero_le_one le_rfl hv0 hv1)
    (hS₂v 0 v le_rfl zero_le_one hv0 hv1) (hS₂v 1 v zero_le_one le_rfl hv0 hv1)
  have hdw := hasDerivAt_coonsMap_w B S dS₃w dS₃w dS₆w dS₆w u v w
    (hS₃w u w hu0 hu1 hw0 hw1) (hS₄w u w hu0 hu1 hw0 hw1)
    (hS₅w v w hv0 hv1 hw0 hw1) (hS₆w v w hv0 hv1 hw0 hw1)
    (hS₃w 0 w le_rfl zero_le_one hw0 hw1) (hS₃w 1 w zero_le_one le_rfl hw0 hw1)
    (hS₄w 0 w le_rfl zero_le_one hw0 hw1) (hS₄w 1 w zero_le_one le_rfl hw0 hw1)
  rw [hlam.1, smul_zero, zero_add, hphi1_eq] at hdu
  rw [hlam.2.1, smul_zero, zero_add, hphi2_eq] at hdv
  rw [hlam.2.2, smul_zero, zero_add, hphi3_eq] at hdw
  rw [jacobianDet_def, hdu.deriv, hdv.deriv, hdw.deriv]
  exact hτ.trans (hdetH u v w hu0 hu1 hv0 hv1 hw0 hw1)

/-- Non-degenerate curved-face witness for Corollary 2: taking curved opposite left/right faces
`S₆(v, w) = ((1/4)/(1 + v²), v, w)` and `S₅ = S₆ + (1, 0, 0)` together with ruled bottom/top
and front/back faces `S₁(u, v) = ((1/4)/(1 + v²) + u, v, 0)`, `S₂ = S₁ + (0, 0, 1)`,
`S₃(u, w) = (1/4 + u, 0, w)`, `S₄ = S₃ + (0, 1, 0)`, the Coons volume mapping has strictly positive
Jacobian determinant on `[0, 1]^3` for any blending pair `B`. -/
theorem curved_translation_coons_witness (B : BlendingPair) :
    let b : ℝ → ℝ := fun v ↦ (1 / 4) / (1 + v ^ 2)
    let S : BoundarySurfaces :=
      { S₁ := fun u v ↦ mkVec3 (b v + u) v 0
        S₂ := fun u v ↦ mkVec3 (b v + u) v 1
        S₃ := fun u w ↦ mkVec3 (b 0 + u) 0 w
        S₄ := fun u w ↦ mkVec3 (b 1 + u) 1 w
        S₅ := fun v w ↦ mkVec3 (b v + 1) v w
        S₆ := fun v w ↦ mkVec3 (b v) v w
        compat_S₁_S₆ := fun v ↦ by simp
        compat_S₁_S₅ := fun v ↦ by simp
        compat_S₁_S₃ := fun u ↦ by simp
        compat_S₁_S₄ := fun u ↦ by simp
        compat_S₂_S₃ := fun u ↦ by simp
        compat_S₂_S₄ := fun u ↦ by simp
        compat_S₂_S₆ := fun v ↦ by simp
        compat_S₂_S₅ := fun v ↦ by simp
        compat_S₃_S₆ := fun w ↦ by simp
        compat_S₃_S₅ := fun w ↦ by simp
        compat_S₄_S₆ := fun w ↦ by simp
        compat_S₄_S₅ := fun w ↦ by simp }
    S.S₆ 1 0 0 ≠ S.S₆ 0 0 0 ∧
    ∀ u v w : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      0 < jacobianDet (coonsMap B S) u v w := by
  intro b S
  refine ⟨by norm_num [S, b, mkVec3_apply_zero], ?_⟩
  intro u v w hu0 hu1 hv0 hv1 hw0 hw1
  let db : ℝ → ℝ := fun y ↦ -(1 / 2) * y / (1 + y ^ 2) ^ 2
  let dS₁u : ℝ → ℝ → Vec3 := fun _ _ ↦ mkVec3 1 0 0
  let dS₃u : ℝ → ℝ → Vec3 := fun _ _ ↦ mkVec3 1 0 0
  let dS₁v : ℝ → ℝ → Vec3 := fun _ y ↦ mkVec3 (db y) 1 0
  let dS₆v : ℝ → ℝ → Vec3 := fun y _ ↦ mkVec3 (db y) 1 0
  let dS₃w : ℝ → ℝ → Vec3 := fun _ _ ↦ mkVec3 0 0 1
  let dS₆w : ℝ → ℝ → Vec3 := fun _ _ ↦ mkVec3 0 0 1
  have hdb : ∀ y : ℝ, HasDerivAt b (db y) y := fun y ↦ by
    have hden : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (0 + ↑2 * y ^ (2 - 1) * 1) y :=
      (hasDerivAt_const y (1 : ℝ)).fun_add ((hasDerivAt_id' y).pow 2)
    have hinv := hd.inv hden
    have hdiv := hinv.const_mul (1 / 4 : ℝ)
    convert hdiv using 1
    · rfl
    · change -(1 / 2) * y / (1 + y ^ 2) ^ 2 = _
      field_simp [hden]; ring
  have hS₁u : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      HasDerivAt (fun t ↦ S.S₁ t y) (dS₁u x y) x := fun x y _ _ _ _ ↦ by
    have hfun : (fun t ↦ S.S₁ t y) = fun t ↦ t • mkVec3 1 0 0 + mkVec3 (b y) y 0 := by
      ext t c; fin_cases c <;>
        (simp only [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
         try simp only [Fin.zero_eta, mkVec3_apply_zero];
         try simp only [Fin.mk_one, mkVec3_apply_one];
         try simp only [Fin.reduceFinMk, mkVec3_apply_two];
         ring)
    rw [hfun]
    convert ((hasDerivAt_id' x).smul_const (mkVec3 1 0 0)).add_const (mkVec3 (b y) y 0) using 1
    exact (one_smul ℝ _).symm
  have hS₃u : ∀ x z, 0 ≤ x → x ≤ 1 → 0 ≤ z → z ≤ 1 →
      HasDerivAt (fun t ↦ S.S₃ t z) (dS₃u x z) x := fun x z _ _ _ _ ↦ by
    have hfun : (fun t ↦ S.S₃ t z) = fun t ↦ t • mkVec3 1 0 0 + mkVec3 (b 0) 0 z := by
      ext t c; fin_cases c <;>
        (simp only [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
         try simp only [Fin.zero_eta, mkVec3_apply_zero];
         try simp only [Fin.mk_one, mkVec3_apply_one];
         try simp only [Fin.reduceFinMk, mkVec3_apply_two];
         ring)
    rw [hfun]
    convert ((hasDerivAt_id' x).smul_const (mkVec3 1 0 0)).add_const (mkVec3 (b 0) 0 z) using 1
    exact (one_smul ℝ _).symm
  have hS₁v : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      HasDerivAt (fun t ↦ S.S₁ x t) (dS₁v x y) y := fun x y _ _ _ _ ↦ by
    have hfun : (fun t ↦ S.S₁ x t) = fun t ↦
        (b t) • mkVec3 1 0 0 + (t • mkVec3 0 1 0 + mkVec3 x 0 0) := by
      ext t c; fin_cases c <;>
        (simp only [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
         try simp only [Fin.zero_eta, mkVec3_apply_zero];
         try simp only [Fin.mk_one, mkVec3_apply_one];
         try simp only [Fin.reduceFinMk, mkVec3_apply_two];
         ring)
    rw [hfun]
    have hd1 := (hdb y).smul_const (mkVec3 1 0 0)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t • mkVec3 0 1 0 + mkVec3 x 0 0) (mkVec3 0 1 0) y := by
      convert ((hasDerivAt_id' y).smul_const (mkVec3 0 1 0)).add_const (mkVec3 x 0 0) using 1
      exact (one_smul ℝ _).symm
    convert hd1.fun_add hd2 using 1
    ext c; fin_cases c <;>
      (simp only [dS₁v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
       try simp only [Fin.zero_eta, mkVec3_apply_zero];
       try simp only [Fin.mk_one, mkVec3_apply_one];
       try simp only [Fin.reduceFinMk, mkVec3_apply_two];
       ring)
  have hS₆v : ∀ y z, 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      HasDerivAt (fun t ↦ S.S₆ t z) (dS₆v y z) y := fun y z _ _ _ _ ↦ by
    have hfun : (fun t ↦ S.S₆ t z) = fun t ↦
        (b t) • mkVec3 1 0 0 + (t • mkVec3 0 1 0 + mkVec3 0 0 z) := by
      ext t c; fin_cases c <;>
        (simp only [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
         try simp only [Fin.zero_eta, mkVec3_apply_zero];
         try simp only [Fin.mk_one, mkVec3_apply_one];
         try simp only [Fin.reduceFinMk, mkVec3_apply_two];
         ring)
    rw [hfun]
    have hd1 := (hdb y).smul_const (mkVec3 1 0 0)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t • mkVec3 0 1 0 + mkVec3 0 0 z) (mkVec3 0 1 0) y := by
      convert ((hasDerivAt_id' y).smul_const (mkVec3 0 1 0)).add_const (mkVec3 0 0 z) using 1
      exact (one_smul ℝ _).symm
    convert hd1.fun_add hd2 using 1
    ext c; fin_cases c <;>
      (simp only [dS₆v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
       try simp only [Fin.zero_eta, mkVec3_apply_zero];
       try simp only [Fin.mk_one, mkVec3_apply_one];
       try simp only [Fin.reduceFinMk, mkVec3_apply_two];
       ring)
  have hS₃w : ∀ x z, 0 ≤ x → x ≤ 1 → 0 ≤ z → z ≤ 1 →
      HasDerivAt (fun t ↦ S.S₃ x t) (dS₃w x z) z := fun x z _ _ _ _ ↦ by
    have hfun : (fun t ↦ S.S₃ x t) = fun t ↦ t • mkVec3 0 0 1 + mkVec3 (b 0 + x) 0 0 := by
      ext t c; fin_cases c <;>
        (simp only [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
         try simp only [Fin.zero_eta, mkVec3_apply_zero];
         try simp only [Fin.mk_one, mkVec3_apply_one];
         try simp only [Fin.reduceFinMk, mkVec3_apply_two];
         ring)
    rw [hfun]
    convert ((hasDerivAt_id' z).smul_const (mkVec3 0 0 1)).add_const (mkVec3 (b 0 + x) 0 0) using 1
    exact (one_smul ℝ _).symm
  have hS₆w : ∀ y z, 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      HasDerivAt (fun t ↦ S.S₆ y t) (dS₆w y z) z := fun y z _ _ _ _ ↦ by
    have hfun : (fun t ↦ S.S₆ y t) = fun t ↦ t • mkVec3 0 0 1 + mkVec3 (b y) y 0 := by
      ext t c; fin_cases c <;>
        (simp only [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
         try simp only [Fin.zero_eta, mkVec3_apply_zero];
         try simp only [Fin.mk_one, mkVec3_apply_one];
         try simp only [Fin.reduceFinMk, mkVec3_apply_two];
         ring)
    rw [hfun]
    convert ((hasDerivAt_id' z).smul_const (mkVec3 0 0 1)).add_const (mkVec3 (b y) y 0) using 1
    exact (one_smul ℝ _).symm
  have hb_bounds : ∀ y : ℝ, 0 < b y ∧ b y ≤ 1 / 4 := fun y ↦ by
    have hden : (0 : ℝ) < 1 + y ^ 2 := by positivity
    refine ⟨div_pos (by norm_num) hden, ?_⟩
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg y]
  refine jacobianDet_pos_of_face_shifts B S
    (mkVec3 1 0 0) (mkVec3 (b 1 - b 0) 1 0) (mkVec3 0 0 1)
    dS₁u dS₃u dS₁v dS₆v dS₃w dS₆w (by norm_num : (0 : ℝ) < 1 / 2)
    (fun y z ↦ by
      ext c; fin_cases c
      · simp only [S, PiLp.add_apply, Fin.zero_eta, mkVec3_apply_zero]
      · simp only [S, PiLp.add_apply, Fin.mk_one, mkVec3_apply_one]; ring
      · simp only [S, PiLp.add_apply, Fin.reduceFinMk, mkVec3_apply_two]; ring)
    (fun x z ↦ by
      ext c; fin_cases c <;>
        (simp only [S, PiLp.add_apply];
         try simp only [Fin.zero_eta, mkVec3_apply_zero];
         try simp only [Fin.mk_one, mkVec3_apply_one];
         try simp only [Fin.reduceFinMk, mkVec3_apply_two];
         ring))
    (fun x y ↦ by
      ext c; fin_cases c <;>
        (simp only [S, PiLp.add_apply];
         try simp only [Fin.zero_eta, mkVec3_apply_zero];
         try simp only [Fin.mk_one, mkVec3_apply_one];
         try simp only [Fin.reduceFinMk, mkVec3_apply_two];
         ring))
    ?_ ?_ ?_ hS₁u hS₃u hS₁v hS₆v hS₃w hS₆w ?_ hu0 hu1 hv0 hv1 hw0 hw1
  · rw [Set.disjoint_left]; rintro _ ⟨⟨y, z⟩, _, rfl⟩ ⟨⟨y', z'⟩, _, h⟩
    have h0 := congrArg (fun p : Vec3 ↦ p 0) h
    simp only [S, Function.uncurry, mkVec3_apply_zero] at h0
    linarith [(hb_bounds y).1, (hb_bounds y').2]
  · rw [Set.disjoint_left]; rintro _ ⟨⟨x, z⟩, _, rfl⟩ ⟨⟨x', z'⟩, _, h⟩
    have h1 := congrArg (fun p : Vec3 ↦ p 1) h
    simp only [S, Function.uncurry, mkVec3_apply_one] at h1
    linarith
  · rw [Set.disjoint_left]; rintro _ ⟨⟨x, y⟩, _, rfl⟩ ⟨⟨x', y'⟩, _, h⟩
    have h2 := congrArg (fun p : Vec3 ↦ p 2) h
    simp only [S, Function.uncurry, mkVec3_apply_two] at h2
    linarith
  · intro x y z _ _ _ _ _ _
    have hdet : det3 (H1 dS₁u dS₃u x y z) (H2 dS₁v dS₆v x y z) (H3 dS₃w dS₆w x y z) = 1 := by
      simp only [H1, H2, H3, dS₁u, dS₃u, dS₁v, dS₆v, dS₃w, dS₆w, det3_eq,
        PiLp.add_apply, PiLp.sub_apply,
        mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
      ring
    linarith

/-- Bilinear Coons patch interpolating four corner vertices `(p₀₀, p₁₀, p₀₁, p₁₁)`, bridging
`CoonsPatch.bilinear` from `PaperLib.NumericalAnalysis.Approximation.CoonsPatch`. -/
def bilinearPatch (p₀₀ p₁₀ p₀₁ p₁₁ : Vec3) (s t : ℝ) : Vec3 :=
  CoonsPatch.bilinear p₀₀ p₁₀ p₀₁ p₁₁ s t

/-- Definitional formula for `bilinearPatch`. -/
theorem bilinearPatch_def (p₀₀ p₁₀ p₀₁ p₁₁ : Vec3) (s t : ℝ) :
    bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ s t =
      ((1 - s) * (1 - t)) • p₀₀ + (s * (1 - t)) • p₁₀ +
      ((1 - s) * t) • p₀₁ + (s * t) • p₁₁ := by
  ext c
  simp only [bilinearPatch, CoonsPatch.bilinear_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Boundary surfaces of a hexahedral Coons volume whose six faces are bilinear patches between
eight corner vertices `c_{ijk}` (`i, j, k ∈ {0, 1}`). -/
def hexahedralBilinearBoundaries
    (c000 c100 c010 c110 c001 c101 c011 c111 : Vec3) : BoundarySurfaces where
  S₁ := bilinearPatch c000 c100 c010 c110
  S₂ := bilinearPatch c001 c101 c011 c111
  S₃ := bilinearPatch c000 c100 c001 c101
  S₄ := bilinearPatch c010 c110 c011 c111
  S₅ := bilinearPatch c100 c110 c101 c111
  S₆ := bilinearPatch c000 c010 c001 c011
  compat_S₁_S₆ := fun v ↦ by simp [bilinearPatch_def]
  compat_S₁_S₅ := fun v ↦ by simp [bilinearPatch_def]
  compat_S₁_S₃ := fun u ↦ by simp [bilinearPatch_def]
  compat_S₁_S₄ := fun u ↦ by simp [bilinearPatch_def]
  compat_S₂_S₃ := fun u ↦ by simp [bilinearPatch_def]
  compat_S₂_S₄ := fun u ↦ by simp [bilinearPatch_def]
  compat_S₂_S₆ := fun v ↦ by simp [bilinearPatch_def]
  compat_S₂_S₅ := fun v ↦ by simp [bilinearPatch_def]
  compat_S₃_S₆ := fun w ↦ by simp [bilinearPatch_def]
  compat_S₃_S₅ := fun w ↦ by simp [bilinearPatch_def]
  compat_S₄_S₆ := fun w ↦ by simp [bilinearPatch_def]
  compat_S₄_S₅ := fun w ↦ by simp [bilinearPatch_def]

/-- Face `S₁` of `hexahedralBilinearBoundaries`. -/
theorem hexahedralBilinearBoundaries_S₁
    (c000 c100 c010 c110 c001 c101 c011 c111 : Vec3) :
    (hexahedralBilinearBoundaries c000 c100 c010 c110 c001 c101 c011 c111).S₁ =
      bilinearPatch c000 c100 c010 c110 := by rfl

/-- Face `S₂` of `hexahedralBilinearBoundaries`. -/
theorem hexahedralBilinearBoundaries_S₂
    (c000 c100 c010 c110 c001 c101 c011 c111 : Vec3) :
    (hexahedralBilinearBoundaries c000 c100 c010 c110 c001 c101 c011 c111).S₂ =
      bilinearPatch c001 c101 c011 c111 := by rfl

/-- Face `S₃` of `hexahedralBilinearBoundaries`. -/
theorem hexahedralBilinearBoundaries_S₃
    (c000 c100 c010 c110 c001 c101 c011 c111 : Vec3) :
    (hexahedralBilinearBoundaries c000 c100 c010 c110 c001 c101 c011 c111).S₃ =
      bilinearPatch c000 c100 c001 c101 := by rfl

/-- Face `S₄` of `hexahedralBilinearBoundaries`. -/
theorem hexahedralBilinearBoundaries_S₄
    (c000 c100 c010 c110 c001 c101 c011 c111 : Vec3) :
    (hexahedralBilinearBoundaries c000 c100 c010 c110 c001 c101 c011 c111).S₄ =
      bilinearPatch c010 c110 c011 c111 := by rfl

/-- Face `S₅` of `hexahedralBilinearBoundaries`. -/
theorem hexahedralBilinearBoundaries_S₅
    (c000 c100 c010 c110 c001 c101 c011 c111 : Vec3) :
    (hexahedralBilinearBoundaries c000 c100 c010 c110 c001 c101 c011 c111).S₅ =
      bilinearPatch c100 c110 c101 c111 := by rfl

/-- Face `S₆` of `hexahedralBilinearBoundaries`. -/
theorem hexahedralBilinearBoundaries_S₆
    (c000 c100 c010 c110 c001 c101 c011 c111 : Vec3) :
    (hexahedralBilinearBoundaries c000 c100 c010 c110 c001 c101 c011 c111).S₆ =
      bilinearPatch c000 c010 c001 c011 := by rfl

/-- Trilinear interpolation volume determined by eight corner vertices `c_{ijk}`. -/
def trilinearVolume (c000 c100 c010 c110 c001 c101 c011 c111 : Vec3) (u v w : ℝ) : Vec3 :=
  ((1 - u) * (1 - v) * (1 - w)) • c000 + (u * (1 - v) * (1 - w)) • c100 +
  ((1 - u) * v * (1 - w)) • c010 + (u * v * (1 - w)) • c110 +
  ((1 - u) * (1 - v) * w) • c001 + (u * (1 - v) * w) • c101 +
  ((1 - u) * v * w) • c011 + (u * v * w) • c111

/-- Definitional formula for `trilinearVolume`. -/
theorem trilinearVolume_def (c000 c100 c010 c110 c001 c101 c011 c111 : Vec3) (u v w : ℝ) :
    trilinearVolume c000 c100 c010 c110 c001 c101 c011 c111 u v w =
      ((1 - u) * (1 - v) * (1 - w)) • c000 + (u * (1 - v) * (1 - w)) • c100 +
      ((1 - u) * v * (1 - w)) • c010 + (u * v * (1 - w)) • c110 +
      ((1 - u) * (1 - v) * w) • c001 + (u * (1 - v) * w) • c101 +
      ((1 - u) * v * w) • c011 + (u * v * w) • c111 := by rfl

/-- With linear blending and bilinear boundary patches, the Coons volume mapping coincides with
the trilinear interpolation volume. -/
theorem coonsMap_hexahedralBilinear_eq_trilinear
    (c000 c100 c010 c110 c001 c101 c011 c111 : Vec3) (u v w : ℝ) :
    coonsMap linearBlending
      (hexahedralBilinearBoundaries c000 c100 c010 c110 c001 c101 c011 c111) u v w =
      trilinearVolume c000 c100 c010 c110 c001 c101 c011 c111 u v w := by
  ext i
  simp only [coonsMap_def, linearBlending_F₀, linearBlending_F₁, hexahedralBilinearBoundaries,
    bilinearPatch_def, trilinearVolume, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- **Corollary 3 (repaired)**: For a hexahedral Coons volume with linear
blending and bilinear boundary faces forming a positively oriented non-degenerate parallelepiped
spanned by edge vectors `e₁, e₂, e₃` (with `det(e₁, e₂, e₃) > 0`), the Jacobian determinant is
identically equal to `det(e₁, e₂, e₃) > 0` everywhere on `[0, 1]^3`, so the Coons volume mapping
is regular. -/
theorem jacobianDet_pos_of_parallelepiped (p₀ e₁ e₂ e₃ : Vec3) (hdet : 0 < det3 e₁ e₂ e₃)
    (u v w : ℝ) :
    let S := hexahedralBilinearBoundaries
      p₀ (p₀ + e₁) (p₀ + e₂) (p₀ + e₁ + e₂)
      (p₀ + e₃) (p₀ + e₁ + e₃) (p₀ + e₂ + e₃) (p₀ + e₁ + e₂ + e₃)
    jacobianDet (coonsMap linearBlending S) u v w = det3 e₁ e₂ e₃ ∧
      0 < jacobianDet (coonsMap linearBlending S) u v w := by
  intro S
  have haff : ∀ x y z, coonsMap linearBlending S x y z = p₀ + x • e₁ + y • e₂ + z • e₃ := by
    intro x y z
    rw [coonsMap_hexahedralBilinear_eq_trilinear]
    ext i
    simp only [trilinearVolume, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdu : HasDerivAt (fun x ↦ coonsMap linearBlending S x v w) e₁ u := by
    have hfun : (fun x ↦ coonsMap linearBlending S x v w) =
        fun x ↦ x • e₁ + (p₀ + v • e₂ + w • e₃) := funext fun x ↦ by rw [haff]; abel
    rw [hfun]
    convert ((hasDerivAt_id' u).smul_const e₁).add_const (p₀ + v • e₂ + w • e₃) using 1
    exact (one_smul ℝ e₁).symm
  have hdv : HasDerivAt (fun y ↦ coonsMap linearBlending S u y w) e₂ v := by
    have hfun : (fun y ↦ coonsMap linearBlending S u y w) =
        fun y ↦ y • e₂ + (p₀ + u • e₁ + w • e₃) := funext fun y ↦ by rw [haff]; abel
    rw [hfun]
    convert ((hasDerivAt_id' v).smul_const e₂).add_const (p₀ + u • e₁ + w • e₃) using 1
    exact (one_smul ℝ e₂).symm
  have hdw : HasDerivAt (fun z ↦ coonsMap linearBlending S u v z) e₃ w := by
    have hfun : (fun z ↦ coonsMap linearBlending S u v z) =
        fun z ↦ z • e₃ + (p₀ + u • e₁ + v • e₂) := funext fun z ↦ by rw [haff]; abel
    rw [hfun]
    convert ((hasDerivAt_id' w).smul_const e₃).add_const (p₀ + u • e₁ + v • e₂) using 1
    exact (one_smul ℝ e₃).symm
  have heq : jacobianDet (coonsMap linearBlending S) u v w = det3 e₁ e₂ e₃ := by
    rw [jacobianDet_def, hdu.deriv, hdv.deriv, hdw.deriv]
  exact ⟨heq, heq ▸ hdet⟩

/-- **Counterexample to the literal statement of Corollary 3** (`arXiv:2512.21656v1`): A
bilinearly parameterized Coons volume with linear blending whose front face `S₃` is the unit
square `[0, 1] × {0} × [0, 1]` and whose opposing top-back edge is tapered to
`c₀₁₁ = (0, 1/2, 1/2)`, `c₁₁₁ = (1, 1/2, 1/2)` (keeping `c₁₀₀ - c₀₀₀ = c₁₀₁ - c₀₀₁`,
`c₀₁₀ - c₀₀₀ = c₁₁₀ - c₁₀₀`, and `c₀₁₁ - c₀₀₁ = c₁₁₁ - c₁₀₁`) has all six boundary faces
planar, injective on `[0, 1]^2`, and pairwise non-intersecting outside their shared edges
(including disjoint opposite faces on `[0, 1]^2`), yet its Jacobian determinant
`1 - v / 2 - w / 2` vanishes at `(1/2, 1, 1) ∈ [0, 1]^3`. -/
theorem corollary2_literal_counterexample :
    let c000 := mkVec3 0 0 0
    let c100 := mkVec3 1 0 0
    let c010 := mkVec3 0 1 0
    let c110 := mkVec3 1 1 0
    let c001 := mkVec3 0 0 1
    let c101 := mkVec3 1 0 1
    let c011 := mkVec3 0 (1 / 2) (1 / 2)
    let c111 := mkVec3 1 (1 / 2) (1 / 2)
    let S := hexahedralBilinearBoundaries c000 c100 c010 c110 c001 c101 c011 c111
    let sq := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    (c100 - c000 = c101 - c001) ∧
    (c010 - c000 = c110 - c100) ∧
    (c011 - c001 = c111 - c101) ∧
    Disjoint ((Function.uncurry S.S₅) '' sq) ((Function.uncurry S.S₆) '' sq) ∧
    Disjoint ((Function.uncurry S.S₃) '' sq) ((Function.uncurry S.S₄) '' sq) ∧
    Disjoint ((Function.uncurry S.S₁) '' sq) ((Function.uncurry S.S₂) '' sq) ∧
    Set.InjOn (Function.uncurry S.S₅) sq ∧
    Set.InjOn (Function.uncurry S.S₆) sq ∧
    jacobianDet (coonsMap linearBlending S) (1 / 2) 1 1 = 0 := by
  intro c000 c100 c010 c110 c001 c101 c011 c111 S sq
  have hpar1 : c100 - c000 = c101 - c001 := by
    ext i
    fin_cases i <;>
      (simp only [c000, c100, c001, c101, PiLp.sub_apply];
       norm_num [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two])
  have hpar2 : c010 - c000 = c110 - c100 := by
    ext i
    fin_cases i <;>
      (simp only [c000, c100, c010, c110, PiLp.sub_apply];
       norm_num [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two])
  have hpar3 : c011 - c001 = c111 - c101 := by
    ext i
    fin_cases i <;>
      (simp only [c001, c101, c011, c111, PiLp.sub_apply];
       norm_num [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two])
  have hval : ∀ u v w, coonsMap linearBlending S u v w =
      mkVec3 u (v * (1 - w / 2)) (w * (1 - v / 2)) := by
    intro u v w
    rw [coonsMap_hexahedralBilinear_eq_trilinear]
    ext i
    fin_cases i
    · simp only [trilinearVolume, c000, c100, c010, c110, c001, c101, c011, c111,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, mkVec3_apply_zero]; ring
    · simp only [trilinearVolume, c000, c100, c010, c110, c001, c101, c011, c111,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, mkVec3_apply_one]; ring
    · simp only [trilinearVolume, c000, c100, c010, c110, c001, c101, c011, c111,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk, mkVec3_apply_two]; ring
  have hS_inj : ∀ {v₁ w₁ v₂ w₂ : ℝ},
      0 ≤ v₁ → v₁ ≤ 1 → 0 ≤ w₁ → w₁ ≤ 1 →
      0 ≤ v₂ → v₂ ≤ 1 → 0 ≤ w₂ → w₂ ≤ 1 →
      v₁ * (1 - w₁ / 2) = v₂ * (1 - w₂ / 2) →
      w₁ * (1 - v₁ / 2) = w₂ * (1 - v₂ / 2) →
      v₁ = v₂ ∧ w₁ = w₂ := by
    intro v₁ w₁ v₂ w₂ _ hv1' hw1 _ hv2 _ hw2 _ hy hz
    have hdiff : v₁ - w₁ = v₂ - w₂ := by linarith
    have hw_eq : w₂ = w₁ + (v₂ - v₁) := by linarith
    have hfac : (v₂ - v₁) * (1 - (v₂ + w₁) / 2) = 0 := by
      calc (v₂ - v₁) * (1 - (v₂ + w₁) / 2)
          = v₂ * (1 - (w₁ + (v₂ - v₁)) / 2) - v₁ * (1 - w₁ / 2) := by ring
        _ = v₂ * (1 - w₂ / 2) - v₁ * (1 - w₁ / 2) := by rw [← hw_eq]
        _ = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hv | hdeg
    · have : v₁ = v₂ := by linarith
      exact ⟨this, by linarith⟩
    · have hsum2 : v₂ + w₁ = 2 := by linarith
      have hv2_eq : v₂ = 1 := by linarith
      have hw1_eq : w₁ = 1 := by linarith
      have hv1_eq : v₁ = 1 := by nlinarith
      have hw2_eq : w₂ = 1 := by linarith
      exact ⟨by linarith, by linarith⟩
  have hS5_eval : ∀ v w, S.S₅ v w = mkVec3 1 (v * (1 - w / 2)) (w * (1 - v / 2)) := fun v w ↦ by
    simpa [S, coonsMap_boundary_u1] using hval 1 v w
  have hS6_eval : ∀ v w, S.S₆ v w = mkVec3 0 (v * (1 - w / 2)) (w * (1 - v / 2)) := fun v w ↦ by
    simpa [S, coonsMap_boundary_u0] using hval 0 v w
  have hS1_eval : ∀ u v, S.S₁ u v = mkVec3 u v 0 := fun u v ↦ by
    simpa [S, coonsMap_boundary_w0] using hval u v 0
  have hS2_eval : ∀ u v, S.S₂ u v = mkVec3 u (v / 2) (1 - v / 2) := fun u v ↦ by
    have h := hval u v 1
    simp only [coonsMap_boundary_w1] at h
    rw [h]
    ext c; fin_cases c
    · simp only [Fin.zero_eta, mkVec3_apply_zero]
    · simp only [Fin.mk_one, mkVec3_apply_one]; ring
    · simp only [Fin.reduceFinMk, mkVec3_apply_two]; ring
  have hS3_eval : ∀ u w, S.S₃ u w = mkVec3 u 0 w := fun u w ↦ by
    simpa [S, coonsMap_boundary_v0] using hval u 0 w
  have hS4_eval : ∀ u w, S.S₄ u w = mkVec3 u (1 - w / 2) (w / 2) := fun u w ↦ by
    have h := hval u 1 w
    simp only [coonsMap_boundary_v1] at h
    rw [h]
    ext c; fin_cases c
    · simp only [Fin.zero_eta, mkVec3_apply_zero]
    · simp only [Fin.mk_one, mkVec3_apply_one]; ring
    · simp only [Fin.reduceFinMk, mkVec3_apply_two]; ring
  have hdisj56 : Disjoint ((Function.uncurry S.S₅) '' sq) ((Function.uncurry S.S₆) '' sq) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨v, w⟩, _, rfl⟩ ⟨⟨v', w'⟩, _, h⟩
    have h0 := congrArg (fun p : Vec3 ↦ p 0) h
    simp only [Function.uncurry, hS5_eval, hS6_eval, mkVec3_apply_zero] at h0
    linarith
  have hdisj34 : Disjoint ((Function.uncurry S.S₃) '' sq) ((Function.uncurry S.S₄) '' sq) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨u, w⟩, _, rfl⟩ ⟨⟨u', w'⟩, hw', h⟩
    have h1 := congrArg (fun p : Vec3 ↦ p 1) h
    simp only [Function.uncurry, hS3_eval, hS4_eval, mkVec3_apply_one] at h1
    have hw'1 : w' ≤ 1 := hw'.2.2
    linarith
  have hdisj12 : Disjoint ((Function.uncurry S.S₁) '' sq) ((Function.uncurry S.S₂) '' sq) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨u, v⟩, _, rfl⟩ ⟨⟨u', v'⟩, hv', h⟩
    have h2 := congrArg (fun p : Vec3 ↦ p 2) h
    simp only [Function.uncurry, hS1_eval, hS2_eval, mkVec3_apply_two] at h2
    have hv'1 : v' ≤ 1 := hv'.2.2
    linarith
  have hinj5 : Set.InjOn (Function.uncurry S.S₅) sq := by
    rintro ⟨v₁, w₁⟩ h1 ⟨v₂, w₂⟩ h2 heq
    have hy := congrArg (fun p : Vec3 ↦ p 1) heq
    have hz := congrArg (fun p : Vec3 ↦ p 2) heq
    simp only [Function.uncurry, hS5_eval, mkVec3_apply_one, mkVec3_apply_two] at hy hz
    obtain ⟨hv, hw⟩ := hS_inj h1.1.1 h1.1.2 h1.2.1 h1.2.2 h2.1.1 h2.1.2 h2.2.1 h2.2.2 hy hz
    exact Prod.ext hv hw
  have hinj6 : Set.InjOn (Function.uncurry S.S₆) sq := by
    rintro ⟨v₁, w₁⟩ h1 ⟨v₂, w₂⟩ h2 heq
    have hy := congrArg (fun p : Vec3 ↦ p 1) heq
    have hz := congrArg (fun p : Vec3 ↦ p 2) heq
    simp only [Function.uncurry, hS6_eval, mkVec3_apply_one, mkVec3_apply_two] at hy hz
    obtain ⟨hv, hw⟩ := hS_inj h1.1.1 h1.1.2 h1.2.1 h1.2.2 h2.1.1 h2.1.2 h2.2.1 h2.2.2 hy hz
    exact Prod.ext hv hw
  have hdu : HasDerivAt (fun x ↦ coonsMap linearBlending S x 1 1) (mkVec3 1 0 0) (1 / 2) := by
    have hfun : (fun x ↦ coonsMap linearBlending S x 1 1) =
        fun x ↦ x • mkVec3 1 0 0 + mkVec3 0 (1 / 2) (1 / 2) := funext fun x ↦ by
      rw [hval]
      ext c; fin_cases c <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
         try simp only [Fin.zero_eta, mkVec3_apply_zero];
         try simp only [Fin.mk_one, mkVec3_apply_one];
         try simp only [Fin.reduceFinMk, mkVec3_apply_two];
         ring)
    rw [hfun]
    have h0 : HasDerivAt (fun x : ℝ ↦ x • mkVec3 1 0 0 + mkVec3 0 (1 / 2) (1 / 2))
        ((1 : ℝ) • mkVec3 1 0 0) ((1 : ℝ) / 2) :=
      ((hasDerivAt_id' ((1 : ℝ) / 2)).smul_const (mkVec3 1 0 0)).add_const
        (mkVec3 0 (1 / 2) (1 / 2))
    rwa [one_smul] at h0
  have hdv : HasDerivAt (fun y ↦ coonsMap linearBlending S (1 / 2) y 1)
      (mkVec3 0 (1 / 2) (-1 / 2)) 1 := by
    have hfun : (fun y ↦ coonsMap linearBlending S (1 / 2) y 1) =
        fun y ↦ y • mkVec3 0 (1 / 2) (-1 / 2) + mkVec3 (1 / 2) 0 1 := funext fun y ↦ by
      rw [hval]
      ext c; fin_cases c <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
         try simp only [Fin.zero_eta, mkVec3_apply_zero];
         try simp only [Fin.mk_one, mkVec3_apply_one];
         try simp only [Fin.reduceFinMk, mkVec3_apply_two];
         ring)
    rw [hfun]
    have h0 : HasDerivAt (fun y : ℝ ↦ y • mkVec3 0 (1 / 2) (-1 / 2) + mkVec3 (1 / 2) 0 1)
        ((1 : ℝ) • mkVec3 0 (1 / 2) (-1 / 2)) (1 : ℝ) :=
      ((hasDerivAt_id' (1 : ℝ)).smul_const (mkVec3 0 (1 / 2) (-1 / 2))).add_const
        (mkVec3 (1 / 2) 0 1)
    rwa [one_smul] at h0
  have hdw : HasDerivAt (fun z ↦ coonsMap linearBlending S (1 / 2) 1 z)
      (mkVec3 0 (-1 / 2) (1 / 2)) 1 := by
    have hfun : (fun z ↦ coonsMap linearBlending S (1 / 2) 1 z) =
        fun z ↦ z • mkVec3 0 (-1 / 2) (1 / 2) + mkVec3 (1 / 2) 1 0 := funext fun z ↦ by
      rw [hval]
      ext c; fin_cases c <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
         try simp only [Fin.zero_eta, mkVec3_apply_zero];
         try simp only [Fin.mk_one, mkVec3_apply_one];
         try simp only [Fin.reduceFinMk, mkVec3_apply_two];
         ring)
    rw [hfun]
    have h0 : HasDerivAt (fun z : ℝ ↦ z • mkVec3 0 (-1 / 2) (1 / 2) + mkVec3 (1 / 2) 1 0)
        ((1 : ℝ) • mkVec3 0 (-1 / 2) (1 / 2)) (1 : ℝ) :=
      ((hasDerivAt_id' (1 : ℝ)).smul_const (mkVec3 0 (-1 / 2) (1 / 2))).add_const
        (mkVec3 (1 / 2) 1 0)
    rwa [one_smul] at h0
  refine ⟨hpar1, hpar2, hpar3, hdisj56, hdisj34, hdisj12, hinj5, hinj6, ?_⟩
  rw [jacobianDet_def, hdu.deriv, hdv.deriv, hdw.deriv, det3_eq]
  simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
  ring

end Papers.arxiv_2512_21656
