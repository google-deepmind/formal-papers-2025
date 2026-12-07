module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-Nan Zhu, "Accelerated primal dual fixed
   point algorithm", arXiv:2511.00385, https://arxiv.org/abs/2511.00385. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2511_00385.Basic

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Convergence Analysis of APDFP

Formalizes Section 3 and Appendix (Section 6) of
Ya-Nan Zhu's *Accelerated primal dual fixed point algorithm* (`arXiv:2511.00385v1`):

- Definition 3.1 (Eqs. (3.1)–(3.2), `main.tex:419-433`): `primalDualQ`, `IsSaddlePoint`, and
  `partialPrimalDualGap` (`G_{B₁ × B₂}`).
- Lemma 6.1 (Eq. (6.1), `main.tex:725-737`): `lemma1_gap_identity`.
- Lemma 6.2 (repaired Eq. (6.3) matching Eq. (6.10), `main.tex:760-770, 840-847`):
  `lemma2_primal_dual_estimate`.
- Lemma 6.3 (Eq. (6.11), `main.tex:850-859`): `lemma3_combined_estimate`.
- Theorem 3.2 (Eqs. (3.3)–(3.4), `main.tex:434-456`): `IsAdmissibleAPDFPParams` and
  `theorem1_apdfp_convergence`.
- Corollary 3.3 (Eq. (3.6), `main.tex:458-469`): `corollary1_apdfp_rate`.
-/

public section

noncomputable section

open Matrix Set TauCeti
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_00385

/-! ### 1. Partial Primal–Dual Gap and Saddle Points -/

section GapAndSaddle

/-- Real-valued representative `(g* y).toReal` of the Fenchel conjugate of `g`. -/
@[expose] def conjReal {r : ℕ} (g : EuclideanSpace ℝ (Fin r) → ℝ)
    (y : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin r))) (fun u ↦ (g u : EReal)) y).toReal

/-- Defining formula for `conjReal`. -/
theorem conjReal_def {r : ℕ} (g : EuclideanSpace ℝ (Fin r) → ℝ) (y : EuclideanSpace ℝ (Fin r)) :
    conjReal g y =
      (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin r))) (fun u ↦ (g u : EReal)) y).toReal :=
  rfl

/-- Effective domain `dom(g*)` of the Fenchel conjugate of `g`. -/
@[expose] def conjDom {r : ℕ} (g : EuclideanSpace ℝ (Fin r) → ℝ) :
    Set (EuclideanSpace ℝ (Fin r)) :=
  {y | fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin r))) (fun u ↦ (g u : EReal)) y ≠ ⊤}

/-- Membership characterization for `conjDom g`. -/
@[simp, grind =]
theorem mem_conjDom_iff {r : ℕ} {g : EuclideanSpace ℝ (Fin r) → ℝ}
    {y : EuclideanSpace ℝ (Fin r)} :
    y ∈ conjDom g ↔
      fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin r))) (fun u ↦ (g u : EReal)) y ≠ ⊤ :=
  Iff.rfl

/-- On `conjDom g`, `conjReal g y` coerces back to `g*(y)`. -/
theorem coe_conjReal_eq {r : ℕ} {g : EuclideanSpace ℝ (Fin r) → ℝ}
    {y : EuclideanSpace ℝ (Fin r)} (hy : y ∈ conjDom g) :
    (conjReal g y : EReal) =
      fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin r))) (fun u ↦ (g u : EReal)) y :=
  EReal.coe_toReal hy (fenchelConjugate_coe_ne_bot g y)

/-- `conjDom g` is convex. -/
theorem convex_conjDom {r : ℕ} (g : EuclideanSpace ℝ (Fin r) → ℝ) : Convex ℝ (conjDom g) :=
  convex_setOf_ne_top (convex_epigraph_fenchelConjugate (innerₗ _) (fun u ↦ (g u : EReal)))

/-- `conjReal g` is convex on `conjDom g`. -/
theorem convexOn_conjReal {r : ℕ} (g : EuclideanSpace ℝ (Fin r) → ℝ) :
    ConvexOn ℝ (conjDom g) (conjReal g) :=
  convexOn_toReal (convex_epigraph_fenchelConjugate (innerₗ _) (fun u ↦ (g u : EReal)))
    (fenchelConjugate_coe_ne_bot g)

/-- Lower bound `-g 0 ≤ conjReal g y` for every `y ∈ conjDom g`. -/
theorem neg_apply_zero_le_conjReal {r : ℕ} {g : EuclideanSpace ℝ (Fin r) → ℝ}
    {y : EuclideanSpace ℝ (Fin r)} (hy : y ∈ conjDom g) : -g 0 ≤ conjReal g y := by
  have h := sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin r))) (fun u ↦ (g u : EReal)) 0 y
  simp only [innerₗ_apply_apply, inner_zero_left, EReal.coe_zero, zero_sub, ← EReal.coe_neg,
    ← coe_conjReal_eq hy, EReal.coe_le_coe_iff] at h
  exact h

/-- Primal–dual gap kernel `Q(zTilde, z) = (f xTilde + ⟪B xTilde, y⟫ - g*(y)) -
(f x + ⟪B x, yTilde⟫ - g*(yTilde))`. -/
@[expose] def primalDualQ {d r : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (zTilde z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r)) : ℝ :=
  (f zTilde.1 + ⟪B.toEuclideanLin zTilde.1, z.2⟫_ℝ - conjReal g z.2) -
    (f z.1 + ⟪B.toEuclideanLin z.1, zTilde.2⟫_ℝ - conjReal g zTilde.2)

/-- Defining formula for `primalDualQ`. -/
theorem primalDualQ_def {d r : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (zTilde z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r)) :
    primalDualQ f g B zTilde z =
      (f zTilde.1 + ⟪B.toEuclideanLin zTilde.1, z.2⟫_ℝ - conjReal g z.2) -
        (f z.1 + ⟪B.toEuclideanLin z.1, zTilde.2⟫_ℝ - conjReal g zTilde.2) := rfl

/-- Partial primal–dual gap `sup_{z ∈ B₁ × B₂} Q((xTilde, yTilde), z)`. -/
@[expose] def partialPrimalDualGap {d r : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (B₁ : Set (EuclideanSpace ℝ (Fin d))) (B₂ : Set (EuclideanSpace ℝ (Fin r)))
    (xTilde : EuclideanSpace ℝ (Fin d)) (yTilde : EuclideanSpace ℝ (Fin r)) : ℝ :=
  sSup {t : ℝ | ∃ z ∈ B₁ ×ˢ B₂, primalDualQ f g B (xTilde, yTilde) z = t}

/-- Defining formula for `partialPrimalDualGap`. -/
theorem partialPrimalDualGap_def {d r : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (B₁ : Set (EuclideanSpace ℝ (Fin d))) (B₂ : Set (EuclideanSpace ℝ (Fin r)))
    (xTilde : EuclideanSpace ℝ (Fin d)) (yTilde : EuclideanSpace ℝ (Fin r)) :
    partialPrimalDualGap f g B B₁ B₂ xTilde yTilde =
      sSup {t : ℝ | ∃ z ∈ B₁ ×ˢ B₂, primalDualQ f g B (xTilde, yTilde) z = t} := rfl

/-- Saddle-point condition for the min-max problem `min_x max_y f(x) + ⟪B x, y⟫ - g*(y)` on
`ℝ^d × conjDom g`. -/
@[expose] def IsSaddlePoint {d r : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (xHat : EuclideanSpace ℝ (Fin d)) (yHat : EuclideanSpace ℝ (Fin r)) : Prop :=
  yHat ∈ conjDom g ∧
    ∀ (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin r)), y ∈ conjDom g →
      f xHat + ⟪B.toEuclideanLin xHat, y⟫_ℝ - conjReal g y ≤
        f xHat + ⟪B.toEuclideanLin xHat, yHat⟫_ℝ - conjReal g yHat ∧
      f xHat + ⟪B.toEuclideanLin xHat, yHat⟫_ℝ - conjReal g yHat ≤
        f x + ⟪B.toEuclideanLin x, yHat⟫_ℝ - conjReal g yHat

/-- Characterization of `IsSaddlePoint`. -/
theorem isSaddlePoint_iff {d r : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} {B : Matrix (Fin r) (Fin d) ℝ}
    {xHat : EuclideanSpace ℝ (Fin d)} {yHat : EuclideanSpace ℝ (Fin r)} :
    IsSaddlePoint f g B xHat yHat ↔
      yHat ∈ conjDom g ∧
        ∀ (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin r)), y ∈ conjDom g →
          f xHat + ⟪B.toEuclideanLin xHat, y⟫_ℝ - conjReal g y ≤
            f xHat + ⟪B.toEuclideanLin xHat, yHat⟫_ℝ - conjReal g yHat ∧
          f xHat + ⟪B.toEuclideanLin xHat, yHat⟫_ℝ - conjReal g yHat ≤
            f x + ⟪B.toEuclideanLin x, yHat⟫_ℝ - conjReal g yHat := Iff.rfl

/-- At a saddle point `zHat = (xHat, yHat)`, `0 ≤ Q(zTilde, zHat)` for any `yTilde ∈ dom(g*)`.
-/
theorem IsSaddlePoint.primalDualQ_nonneg {d r : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} {B : Matrix (Fin r) (Fin d) ℝ}
    {xHat : EuclideanSpace ℝ (Fin d)} {yHat : EuclideanSpace ℝ (Fin r)}
    (hsad : IsSaddlePoint f g B xHat yHat) (xTilde : EuclideanSpace ℝ (Fin d))
    {yTilde : EuclideanSpace ℝ (Fin r)} (hyTilde : yTilde ∈ conjDom g) :
    0 ≤ primalDualQ f g B (xTilde, yTilde) (xHat, yHat) := by
  have h1 := (hsad.2 xTilde yTilde hyTilde).1
  have h2 := (hsad.2 xTilde yTilde hyTilde).2
  rw [primalDualQ]
  linarith

/-- The set `{Q(\tilde{z}, z) | z ∈ B₁ ×ˢ B₂}` is bounded above whenever `B₁, B₂` are bounded,
`B₂ ⊆ conjDom g`, and `f` is convex and `L_f`-smooth. -/
theorem bddAbove_primalDualQ_image {d r : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_f : ℝ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} {B : Matrix (Fin r) (Fin d) ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : HasLipschitzGrad L_f f grad_f)
    {B₁ : Set (EuclideanSpace ℝ (Fin d))} {B₂ : Set (EuclideanSpace ℝ (Fin r))}
    (hB₁_bdd : Bornology.IsBounded B₁) (hB₂_bdd : Bornology.IsBounded B₂)
    (hB₂_dom : B₂ ⊆ conjDom g) (xTilde : EuclideanSpace ℝ (Fin d))
    (yTilde : EuclideanSpace ℝ (Fin r)) :
    BddAbove {t : ℝ | ∃ z ∈ B₁ ×ˢ B₂, primalDualQ f g B (xTilde, yTilde) z = t} := by
  obtain ⟨R₁, hR₁⟩ := hB₁_bdd.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := hB₂_bdd.exists_norm_le
  refine ⟨f xTilde + ‖B.toEuclideanLin xTilde‖ * max R₂ 0 + g 0 - f 0 +
      ‖grad_f 0‖ * max R₁ 0 + ‖Bᵀ.toEuclideanLin yTilde‖ * max R₁ 0 + conjReal g yTilde, ?_⟩
  rintro t ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  have hfx_low : f 0 + ⟪grad_f 0, x - 0⟫_ℝ ≤ f x :=
    hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt 0) x
  rw [sub_zero] at hfx_low
  have hcs₁ : -⟪grad_f 0, x⟫_ℝ ≤ ‖grad_f 0‖ * max R₁ 0 := by
    calc -⟪grad_f 0, x⟫_ℝ ≤ |⟪grad_f 0, x⟫_ℝ| := neg_le_abs _
      _ ≤ ‖grad_f 0‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖grad_f 0‖ * max R₁ 0 :=
          mul_le_mul_of_nonneg_left ((hR₁ x hx).trans (le_max_left _ _)) (norm_nonneg _)
  have hcs₂ : ⟪B.toEuclideanLin xTilde, y⟫_ℝ ≤ ‖B.toEuclideanLin xTilde‖ * max R₂ 0 := by
    calc ⟪B.toEuclideanLin xTilde, y⟫_ℝ ≤ |⟪B.toEuclideanLin xTilde, y⟫_ℝ| := le_abs_self _
      _ ≤ ‖B.toEuclideanLin xTilde‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖B.toEuclideanLin xTilde‖ * max R₂ 0 :=
          mul_le_mul_of_nonneg_left ((hR₂ y hy).trans (le_max_left _ _)) (norm_nonneg _)
  have hcs₃ : -⟪B.toEuclideanLin x, yTilde⟫_ℝ ≤ ‖Bᵀ.toEuclideanLin yTilde‖ * max R₁ 0 := by
    rw [inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
    calc -⟪Bᵀ.toEuclideanLin yTilde, x⟫_ℝ ≤ |⟪Bᵀ.toEuclideanLin yTilde, x⟫_ℝ| := neg_le_abs _
      _ ≤ ‖Bᵀ.toEuclideanLin yTilde‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Bᵀ.toEuclideanLin yTilde‖ * max R₁ 0 :=
          mul_le_mul_of_nonneg_left ((hR₁ x hx).trans (le_max_left _ _)) (norm_nonneg _)
  have hgy := neg_apply_zero_le_conjReal (hB₂_dom hy)
  rw [primalDualQ]
  linarith

/-- Decomposition of the partial primal–dual gap into a dual supremum minus a primal infimum. -/
theorem partialPrimalDualGap_eq_sub {d r : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_f : ℝ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} {B : Matrix (Fin r) (Fin d) ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : HasLipschitzGrad L_f f grad_f)
    {B₁ : Set (EuclideanSpace ℝ (Fin d))} {B₂ : Set (EuclideanSpace ℝ (Fin r))}
    (hB₁_ne : B₁.Nonempty) (hB₁_bdd : Bornology.IsBounded B₁)
    (hB₂_ne : B₂.Nonempty) (hB₂_bdd : Bornology.IsBounded B₂)
    (hB₂_dom : B₂ ⊆ conjDom g) (xTilde : EuclideanSpace ℝ (Fin d))
    (yTilde : EuclideanSpace ℝ (Fin r)) :
    partialPrimalDualGap f g B B₁ B₂ xTilde yTilde =
      sSup {t : ℝ | ∃ y ∈ B₂, f xTilde + ⟪B.toEuclideanLin xTilde, y⟫_ℝ - conjReal g y = t} -
      sInf {t : ℝ | ∃ x ∈ B₁, f x + ⟪B.toEuclideanLin x, yTilde⟫_ℝ - conjReal g yTilde = t} := by
  let SY := {t : ℝ | ∃ y ∈ B₂, f xTilde + ⟪B.toEuclideanLin xTilde, y⟫_ℝ - conjReal g y = t}
  let SX := {t : ℝ | ∃ x ∈ B₁, f x + ⟪B.toEuclideanLin x, yTilde⟫_ℝ - conjReal g yTilde = t}
  have hSY_ne : SY.Nonempty := let ⟨y₀, hy₀⟩ := hB₂_ne; ⟨_, y₀, hy₀, rfl⟩
  have hSX_ne : SX.Nonempty := let ⟨x₀, hx₀⟩ := hB₁_ne; ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨R₁, hR₁⟩ := hB₁_bdd.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := hB₂_bdd.exists_norm_le
  have hSY_bdd : BddAbove SY := by
    refine ⟨f xTilde + ‖B.toEuclideanLin xTilde‖ * max R₂ 0 + g 0, ?_⟩
    rintro t ⟨y, hy, rfl⟩
    have hcs : ⟪B.toEuclideanLin xTilde, y⟫_ℝ ≤ ‖B.toEuclideanLin xTilde‖ * max R₂ 0 :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hR₂ y hy).trans (le_max_left _ _)) (norm_nonneg _)))
    linarith [neg_apply_zero_le_conjReal (hB₂_dom hy)]
  have hSX_bdd : BddBelow SX := by
    refine ⟨f 0 - ‖grad_f 0‖ * max R₁ 0 - ‖Bᵀ.toEuclideanLin yTilde‖ * max R₁ 0 - conjReal g yTilde,
      ?_⟩
    rintro t ⟨x, hx, rfl⟩
    have hfx_low : f 0 + ⟪grad_f 0, x - 0⟫_ℝ ≤ f x :=
      hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt 0) x
    rw [sub_zero] at hfx_low
    have hcs₁ : -⟪grad_f 0, x⟫_ℝ ≤ ‖grad_f 0‖ * max R₁ 0 :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hR₁ x hx).trans (le_max_left _ _)) (norm_nonneg _)))
    have hcs₃ : -⟪B.toEuclideanLin x, yTilde⟫_ℝ ≤ ‖Bᵀ.toEuclideanLin yTilde‖ * max R₁ 0 := by
      rw [inner_toEuclideanLin_eq_inner_transpose, real_inner_comm]
      exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hR₁ x hx).trans (le_max_left _ _)) (norm_nonneg _)))
    linarith
  have hbdd_all := bddAbove_primalDualQ_image (B := B) hf_conv hf_lip hB₁_bdd hB₂_bdd hB₂_dom
    xTilde yTilde
  have hne_all : {t : ℝ | ∃ z ∈ B₁ ×ˢ B₂, primalDualQ f g B (xTilde, yTilde) z = t}.Nonempty :=
    let ⟨x₀, hx₀⟩ := hB₁_ne; let ⟨y₀, hy₀⟩ := hB₂_ne; ⟨_, ⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, rfl⟩
  apply le_antisymm
  · refine csSup_le hne_all ?_
    rintro t ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact sub_le_sub (le_csSup hSY_bdd ⟨y, hy, rfl⟩) (csInf_le hSX_bdd ⟨x, hx, rfl⟩)
  · rw [sub_le_iff_le_add]
    refine csSup_le hSY_ne ?_
    rintro a ⟨y, hy, rfl⟩
    have hpt : ∀ b ∈ SX, (f xTilde + ⟪B.toEuclideanLin xTilde, y⟫_ℝ - conjReal g y) - b ≤
        partialPrimalDualGap f g B B₁ B₂ xTilde yTilde := by
      rintro b ⟨x, hx, rfl⟩
      exact le_csSup hbdd_all ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    have hinf : (f xTilde + ⟪B.toEuclideanLin xTilde, y⟫_ℝ - conjReal g y) -
        partialPrimalDualGap f g B B₁ B₂ xTilde yTilde ≤ sInf SX := by
      refine le_csInf hSX_ne fun b hb ↦ ?_
      linarith [hpt b hb]
    linarith

end GapAndSaddle

/-! ### 2. One-Step Lemmas -/

section OneStepLemmas

/-- Exact one-step identity for the primal–dual gap kernel
`Q(z_{k+1}^{ag}, z) - (1 - θ_k) Q(z_k^{ag}, z)`. -/
theorem lemma1_gap_identity {d r : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin r) → ℝ) (B : Matrix (Fin r) (Fin d) ℝ)
    (lam : ℝ) (θ γ : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (y₁ : EuclideanSpace ℝ (Fin r))
    {k : ℕ} (hk : 1 ≤ k) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r)) :
    let s := apdfpIter grad_f g B lam θ γ x₁ y₁ k
    let s' := apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1)
    primalDualQ f g B (s'.xAg, s'.yAg) z - (1 - θ k) * primalDualQ f g B (s.xAg, s.yAg) z =
      (f s'.xAg - θ k * f z.1 - (1 - θ k) * f s.xAg) +
      (conjReal g s'.yAg - θ k * conjReal g z.2 - (1 - θ k) * conjReal g s.yAg) +
      θ k * ⟪B.toEuclideanLin s'.x, z.2⟫_ℝ - θ k * ⟪B.toEuclideanLin z.1, s'.y⟫_ℝ := by
  intro s s'
  have hs' : s' = apdfpStep grad_f g B lam (θ k) (γ k) s :=
    apdfpIter_succ_of_one_le grad_f g B lam θ γ x₁ y₁ hk
  have hxAg : s'.xAg = (1 - θ k) • s.xAg + θ k • s'.x := by rw [hs', apdfpStep_xAg]
  have hyAg : s'.yAg = (1 - θ k) • s.yAg + θ k • s'.y := by rw [hs', apdfpStep_yAg]
  simp only [primalDualQ, hxAg, hyAg, map_add, LinearMap.map_smul, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma apdfpStep_y_mem_conjDom {d r : ℕ}
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (B : Matrix (Fin r) (Fin d) ℝ) {lam θk γk : ℝ} (hlam : 0 < lam) (hθ : 0 < θk) (hγ : 0 < γk)
    (s : APDFPState d r) :
    (apdfpStep grad_f g B lam θk γk s).y ∈ conjDom g := by
  obtain ⟨hg_prop, hg_epi, hg_lsc⟩ := convex_coe_properties hg_conv hg_cont
  have hg_conj_prop := isProper_fenchelConjugate_innerₗ hg_prop hg_epi hg_lsc
  have hg_conj_epi := convex_epigraph_fenchelConjugate (innerₗ _) (fun u ↦ (g u : EReal))
  have hg_conj_lsc := lowerSemicontinuous_fenchelConjugate_innerₗ (fun u ↦ (g u : EReal))
  have hτ_pos : 0 < Real.toNNReal (lam * θk / γk) := Real.toNNReal_pos.mpr (by positivity)
  have hsub := smul_sub_proximalMap_mem_subdifferential hg_conj_prop hg_conj_epi hg_conj_lsc
    hτ_pos ((lam * θk / γk) • B.toEuclideanLin (apdfpXBar grad_f B θk γk s) + s.y)
  exact ne_top_of_mem_subdifferential (innerₗ _) hsub

/-- Primal–dual one-step estimate for the APDFP update, established for any `0 < lam`,
`0 < θ k ≤ 1`, `0 < γ k`, `y ∈ conjDom g`, and either `θ k = 1` or `y_k^{ag} ∈ conjDom g`.
The quadratic coefficients `θ_k^2 / (2 γ_k)` and `γ_k / 2` correct the coefficients
`θ_k / (2 γ_k)` and `θ_k / 2` in the source inequality statement. -/
theorem lemma2_primal_dual_estimate {d r : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_f : ℝ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} {K : ℝ≥0} (B : Matrix (Fin r) (Fin d) ℝ)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : HasLipschitzGrad L_f f grad_f)
    (hg_conv : ConvexOn ℝ univ g) (hg_lip : LipschitzWith K g)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (θ γ : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (y₁ : EuclideanSpace ℝ (Fin r))
    {k : ℕ} (hk : 1 ≤ k) (hθ_pos : 0 < θ k) (hθ_le : θ k ≤ 1) (hγ_pos : 0 < γ k)
    (hyk_ag : θ k = 1 ∨ (apdfpIter grad_f g B lam θ γ x₁ y₁ k).yAg ∈ conjDom g)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin r)} (hy : y ∈ conjDom g) :
    let s := apdfpIter grad_f g B lam θ γ x₁ y₁ k
    let s' := apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1)
    let M := metricMat B lam
    (f s'.xAg - (1 - θ k) * f s.xAg - θ k * f x) +
      (conjReal g s'.yAg - (1 - θ k) * conjReal g s.yAg - θ k * conjReal g y) ≤
      θ k * ⟪x - s'.x, Bᵀ.toEuclideanLin s'.y⟫_ℝ -
      θ k * ⟪y - s'.y, B.toEuclideanLin s'.x⟫_ℝ +
      (θ k ^ 2 / (2 * γ k)) * (‖s.x - x‖ ^ 2 - ‖s'.x - x‖ ^ 2 - ‖s'.x - s.x‖ ^ 2) +
      (θ k ^ 2 * L_f / 2) * ‖s'.x - s.x‖ ^ 2 +
      (γ k / 2) * (matNormSq M (s.y - y) - matNormSq M (s'.y - y) - matNormSq M (s'.y - s.y)) := by
  intro s s' M
  have hs' : s' = apdfpStep grad_f g B lam (θ k) (γ k) s :=
    apdfpIter_succ_of_one_le grad_f g B lam θ γ x₁ y₁ hk
  set xMd : EuclideanSpace ℝ (Fin d) := apdfpXMd (θ k) s
  have hxAg : s'.xAg = (1 - θ k) • s.xAg + θ k • s'.x := by rw [hs', apdfpStep_xAg]
  have hyAg : s'.yAg = (1 - θ k) • s.yAg + θ k • s'.y := by rw [hs', apdfpStep_yAg]
  have hxNext : s'.x = s.x - (γ k / θ k) • grad_f xMd - (γ k / θ k) • Bᵀ.toEuclideanLin s'.y := by
    rw [hs', apdfpStep_x]
  -- Part A: Primal estimate (Eq. (6.6), `main.tex:800-806`)
  have hprimal_eq :
      grad_f xMd + Bᵀ.toEuclideanLin s'.y + (θ k / γ k) • (s'.x - s.x) = 0 := by
    have hdiff : s'.x - s.x = -(γ k / θ k) • (grad_f xMd + Bᵀ.toEuclideanLin s'.y) := by
      rw [hxNext]; module
    rw [hdiff, smul_smul, show (θ k / γ k) * -(γ k / θ k) = -1 by field_simp, neg_one_smul]
    abel
  have hinner_primal :
      ⟪θ k • (x - s'.x), grad_f xMd⟫_ℝ + θ k * ⟪x - s'.x, Bᵀ.toEuclideanLin s'.y⟫_ℝ +
        (θ k ^ 2 / γ k) * ⟪x - s'.x, s'.x - s.x⟫_ℝ = 0 := by
    have h0 : ⟪θ k • (x - s'.x),
        grad_f xMd + Bᵀ.toEuclideanLin s'.y + (θ k / γ k) • (s'.x - s.x)⟫_ℝ = 0 := by
      rw [hprimal_eq, inner_zero_right]
    simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right] at h0
    rw [real_inner_smul_left]
    rw [show θ k / γ k * (θ k * ⟪x - s'.x, s'.x - s.x⟫_ℝ) =
        (θ k ^ 2 / γ k) * ⟪x - s'.x, s'.x - s.x⟫_ℝ by ring] at h0
    exact h0
  have hdesc := hf_lip.apply_le_add_inner_add_div_norm_sq xMd s'.xAg
  have hsupp := hf_conv.add_inner_le_of_hasFDerivAt (hf_lip.hasFDerivAt xMd)
    (θ k • x + (1 - θ k) • s.xAg)
  have hconv_f := hf_conv.2 (mem_univ s.xAg) (mem_univ x) (sub_nonneg.mpr hθ_le) hθ_pos.le
    (by ring : (1 - θ k) + θ k = 1)
  have hcomb_eq : (1 - θ k) • s.xAg + θ k • x = θ k • x + (1 - θ k) • s.xAg := add_comm _ _
  rw [hcomb_eq, smul_eq_mul, smul_eq_mul] at hconv_f
  have hvec_gap : ((θ k • x + (1 - θ k) • s.xAg) - xMd) - (s'.xAg - xMd) = θ k • (x - s'.x) := by
    rw [hxAg]; module
  have hdiff_ag_md : s'.xAg - xMd = θ k • (s'.x - s.x) := by
    simp only [hxAg, xMd, apdfpXMd_def]; module
  have hnorm_ag_md : ‖s'.xAg - xMd‖ ^ 2 = θ k ^ 2 * ‖s'.x - s.x‖ ^ 2 := by
    rw [hdiff_ag_md, norm_smul, Real.norm_of_nonneg hθ_pos.le, mul_pow]
  have hgrad_bound : ⟪θ k • (x - s'.x), grad_f xMd⟫_ℝ ≤
      θ k * f x + (1 - θ k) * f s.xAg - f s'.xAg + (θ k ^ 2 * L_f / 2) * ‖s'.x - s.x‖ ^ 2 := by
    rw [← hvec_gap, inner_sub_left, real_inner_comm (grad_f xMd) _,
      real_inner_comm (grad_f xMd) _] at *
    rw [hnorm_ag_md] at hdesc
    linarith
  have hinner_3pt_x :
      2 * ⟪x - s'.x, s'.x - s.x⟫_ℝ = ‖s.x - x‖ ^ 2 - ‖s'.x - x‖ ^ 2 - ‖s'.x - s.x‖ ^ 2 := by
    rw [show s.x - x = (s'.x - x) - (s'.x - s.x) by abel, norm_sub_sq_real,
      show x - s'.x = -(s'.x - x) by abel, inner_neg_left]
    ring
  have hprimal :
      f s'.xAg - (1 - θ k) * f s.xAg - θ k * f x ≤
        θ k * ⟪x - s'.x, Bᵀ.toEuclideanLin s'.y⟫_ℝ +
        (θ k ^ 2 / (2 * γ k)) * (‖s.x - x‖ ^ 2 - ‖s'.x - x‖ ^ 2 - ‖s'.x - s.x‖ ^ 2) +
        (θ k ^ 2 * L_f / 2) * ‖s'.x - s.x‖ ^ 2 := by
    have hmul3 : (θ k ^ 2 / γ k) * ⟪x - s'.x, s'.x - s.x⟫_ℝ =
        (θ k ^ 2 / (2 * γ k)) * (‖s.x - x‖ ^ 2 - ‖s'.x - x‖ ^ 2 - ‖s'.x - s.x‖ ^ 2) := by
      rw [← hinner_3pt_x]; ring
    linarith
  -- Part B: Dual estimate (Eq. (6.9), `main.tex:831-838`)
  obtain ⟨hg_prop, hg_epi, hg_lsc⟩ := convex_coe_properties hg_conv hg_lip.continuous
  have hg_conj_prop := isProper_fenchelConjugate_innerₗ hg_prop hg_epi hg_lsc
  have hg_conj_epi := convex_epigraph_fenchelConjugate (innerₗ _) (fun u ↦ (g u : EReal))
  have hg_conj_lsc := lowerSemicontinuous_fenchelConjugate_innerₗ (fun u ↦ (g u : EReal))
  set τ : ℝ≥0 := Real.toNNReal (lam * θ k / γ k)
  have hτ_pos : 0 < τ := Real.toNNReal_pos.mpr (by positivity)
  have hτ_coe : (τ : ℝ) = lam * θ k / γ k := Real.coe_toNNReal _ (by positivity)
  have hyNext_def : s'.y = proximalMap
      (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin r))) (fun u ↦ (g u : EReal))) τ
      ((lam * θ k / γ k) • B.toEuclideanLin (apdfpXBar grad_f B (θ k) (γ k) s) + s.y) := by
    rw [hs', apdfpStep_y]
  have hsub_y := smul_sub_proximalMap_mem_subdifferential hg_conj_prop hg_conj_epi hg_conj_lsc
    hτ_pos ((lam * θ k / γ k) • B.toEuclideanLin (apdfpXBar grad_f B (θ k) (γ k) s) + s.y)
  rw [← hyNext_def] at hsub_y
  have hyNext_dom : s'.y ∈ conjDom g := ne_top_of_mem_subdifferential (innerₗ _) hsub_y
  have hsub_real := toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hsub_y hy
  simp only [innerₗ_apply_apply] at hsub_real
  have hxBar_rel : apdfpXBar grad_f B (θ k) (γ k) s =
      s'.x + (γ k / θ k) • Bᵀ.toEuclideanLin (s'.y - s.y) := by
    simp only [apdfpXBar_def, hxNext, xMd, map_sub]
    module
  have hgrad_y_eq :
      (τ : ℝ)⁻¹ • (((lam * θ k / γ k) •
        B.toEuclideanLin (apdfpXBar grad_f B (θ k) (γ k) s) + s.y) - s'.y) =
      B.toEuclideanLin s'.x - (γ k / θ k) • M.toEuclideanLin (s'.y - s.y) := by
    rw [hτ_coe, hxBar_rel, map_add, LinearMap.map_smul, smul_add, smul_smul,
      show (lam * θ k / γ k) * (γ k / θ k) = lam by field_simp]
    have hBBt : B.toEuclideanLin (Bᵀ.toEuclideanLin (s'.y - s.y)) =
        (B * Bᵀ).toEuclideanLin (s'.y - s.y) := by
      simp [toEuclideanLin, toLpLin_mul_same]
    have hM_act : M.toEuclideanLin (s'.y - s.y) =
        lam⁻¹ • ((s'.y - s.y) - lam • (B * Bᵀ).toEuclideanLin (s'.y - s.y)) := by
      have hMlin : M.toEuclideanLin =
          lam⁻¹ • (LinearMap.id - lam • (B * Bᵀ).toEuclideanLin) := by
        change (lam⁻¹ • (1 - lam • (B * Bᵀ))).toEuclideanLin = _
        rw [map_smul, map_sub, map_smul]
        simp [toEuclideanLin, toLpLin_one]
      rw [hMlin, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply]
    have hcoeff1 : (lam * θ k / γ k)⁻¹ * (lam * θ k / γ k) = 1 := by field_simp
    have hcoeff2 : (lam * θ k / γ k)⁻¹ * lam = γ k / θ k := by field_simp
    have hcoeff3 : (γ k / θ k) * lam⁻¹ = (lam * θ k / γ k)⁻¹ := by field_simp
    rw [hBBt, hM_act]
    set a := B.toEuclideanLin s'.x
    set b := (B * Bᵀ).toEuclideanLin (s'.y - s.y)
    set c := s'.y - s.y
    have hstep1 : ((lam * θ k / γ k) • a + lam • b + s.y) - s'.y =
        (lam * θ k / γ k) • a + lam • b - (s'.y - s.y) := by module
    rw [hstep1]
    calc (lam * θ k / γ k)⁻¹ • ((lam * θ k / γ k) • a + lam • b - (s'.y - s.y))
        = (lam * θ k / γ k)⁻¹ • ((lam * θ k / γ k) • a + lam • b) -
            (lam * θ k / γ k)⁻¹ • (s'.y - s.y) := smul_sub _ _ _
      _ = ((lam * θ k / γ k)⁻¹ * (lam * θ k / γ k)) • a +
            ((lam * θ k / γ k)⁻¹ * lam) • b - (lam * θ k / γ k)⁻¹ • (s'.y - s.y) := by
          rw [smul_add, smul_smul, smul_smul]
      _ = a + (γ k / θ k) • b - ((γ k / θ k) * lam⁻¹) • (s'.y - s.y) := by
          rw [hcoeff1, one_smul, hcoeff2, hcoeff3]
      _ = a - (γ k / θ k) • (lam⁻¹ • ((s'.y - s.y) - lam • b)) := by
          simp only [smul_sub, smul_smul, inv_mul_cancel₀ hlam_pos.ne', mul_one]
          module
  rw [hgrad_y_eq] at hsub_real
  have hdual_step : θ k * conjReal g s'.y - θ k * conjReal g y ≤
      -θ k * ⟪y - s'.y, B.toEuclideanLin s'.x⟫_ℝ +
      γ k * ⟪y - s'.y, M.toEuclideanLin (s'.y - s.y)⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_right] at hsub_real
    have hmul := mul_le_mul_of_nonneg_left hsub_real hθ_pos.le
    have hcoeff : θ k * (γ k / θ k) = γ k := by field_simp
    change θ k * (conjReal g s'.y + (⟪y - s'.y, B.toEuclideanLin s'.x⟫_ℝ -
      (γ k / θ k) * ⟪y - s'.y, M.toEuclideanLin (s'.y - s.y)⟫_ℝ)) ≤ θ k * conjReal g y at hmul
    rw [mul_add, mul_sub, ← mul_assoc, hcoeff] at hmul
    linarith
  have h3pt_y := inner_mat_three_point (isHermitian_metricMat B lam) y s'.y s.y
  rw [matNormSq_sub_comm M y s.y, matNormSq_sub_comm M y s'.y] at h3pt_y
  have hconv_g : conjReal g s'.yAg ≤ (1 - θ k) * conjReal g s.yAg + θ k * conjReal g s'.y := by
    rcases hyk_ag with hθ1 | hyk_dom
    · rw [hθ1] at hyAg ⊢
      simp [hyAg]
    · rw [hyAg]
      have hcg := (convexOn_conjReal g).2 hyk_dom hyNext_dom (sub_nonneg.mpr hθ_le) hθ_pos.le
        (by ring : (1 - θ k) + θ k = 1)
      simpa [smul_eq_mul] using hcg
  have hdual : conjReal g s'.yAg - (1 - θ k) * conjReal g s.yAg - θ k * conjReal g y ≤
      -θ k * ⟪y - s'.y, B.toEuclideanLin s'.x⟫_ℝ +
      (γ k / 2) * (matNormSq M (s.y - y) - matNormSq M (s'.y - y) - matNormSq M (s'.y - s.y)) := by
    rw [h3pt_y] at hdual_step
    linarith
  linarith

/-- One-step primal–dual gap recursion combining the gap identity and the one-step primal–dual
estimate, valid for any `0 < lam`, `0 < θ k ≤ 1`, `0 < γ k`, `z.2 ∈ conjDom g`, and either
`θ k = 1` or `y_k^{ag} ∈ conjDom g`. -/
theorem lemma3_combined_estimate {d r : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_f : ℝ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} {K : ℝ≥0} (B : Matrix (Fin r) (Fin d) ℝ)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : HasLipschitzGrad L_f f grad_f)
    (hg_conv : ConvexOn ℝ univ g) (hg_lip : LipschitzWith K g)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (θ γ : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (y₁ : EuclideanSpace ℝ (Fin r))
    {k : ℕ} (hk : 1 ≤ k) (hθ_pos : 0 < θ k) (hθ_le : θ k ≤ 1) (hγ_pos : 0 < γ k)
    (hyk_ag : θ k = 1 ∨ (apdfpIter grad_f g B lam θ γ x₁ y₁ k).yAg ∈ conjDom g)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r)} (hz₂ : z.2 ∈ conjDom g) :
    let s := apdfpIter grad_f g B lam θ γ x₁ y₁ k
    let s' := apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1)
    let M := metricMat B lam
    primalDualQ f g B (s'.xAg, s'.yAg) z - (1 - θ k) * primalDualQ f g B (s.xAg, s.yAg) z ≤
      (θ k ^ 2 / (2 * γ k)) * (‖s.x - z.1‖ ^ 2 - ‖s'.x - z.1‖ ^ 2) +
      (θ k ^ 2 / 2) * ((γ k * L_f - 1) / γ k) * ‖s'.x - s.x‖ ^ 2 +
      (γ k / 2) * (matNormSq M (s.y - z.2) - matNormSq M (s'.y - z.2) -
        matNormSq M (s'.y - s.y)) := by
  intro s s' M
  have h1 := lemma1_gap_identity f grad_f g B lam θ γ x₁ y₁ hk z
  have h2 := lemma2_primal_dual_estimate B hf_conv hf_lip hg_conv hg_lip hlam_pos
    θ γ x₁ y₁ hk hθ_pos hθ_le hγ_pos hyk_ag hz₂ (x := z.1)
  have hcross :
      θ k * ⟪z.1 - s'.x, Bᵀ.toEuclideanLin s'.y⟫_ℝ -
        θ k * ⟪z.2 - s'.y, B.toEuclideanLin s'.x⟫_ℝ +
        (θ k * ⟪B.toEuclideanLin s'.x, z.2⟫_ℝ - θ k * ⟪B.toEuclideanLin z.1, s'.y⟫_ℝ) = 0 := by
    rw [inner_sub_left, inner_sub_left, ← inner_toEuclideanLin_eq_inner_transpose B z.1 s'.y,
      ← inner_toEuclideanLin_eq_inner_transpose B s'.x s'.y,
      real_inner_comm z.2 (B.toEuclideanLin s'.x), real_inner_comm s'.y (B.toEuclideanLin s'.x)]
    ring
  have hnorm_coeff :
      (θ k ^ 2 / (2 * γ k)) * (‖s.x - z.1‖ ^ 2 - ‖s'.x - z.1‖ ^ 2 - ‖s'.x - s.x‖ ^ 2) +
        (θ k ^ 2 * L_f / 2) * ‖s'.x - s.x‖ ^ 2 =
      (θ k ^ 2 / (2 * γ k)) * (‖s.x - z.1‖ ^ 2 - ‖s'.x - z.1‖ ^ 2) +
        (θ k ^ 2 / 2) * ((γ k * L_f - 1) / γ k) * ‖s'.x - s.x‖ ^ 2 := by
    field_simp; ring
  linarith

end OneStepLemmas

/-! ### 3. Theorem 3.2 and Corollary 3.3 -/

section ConvergenceTheorems

/-- Admissible APDFP step-size conditions for 1-indexed sequences `θ, γ : ℕ → ℝ`:
`θ 1 = 1`, `0 < θ k`, `0 < γ k`, `γ k * L_f ≤ 1`, coupling inequalities on consecutive ratios,
and monotonicity and uniform boundedness of `(γ k / θ k)^2`. -/
@[expose] def IsAdmissibleAPDFPParams (L_f : ℝ) (θ γ : ℕ → ℝ) : Prop :=
  θ 1 = 1 ∧
  (∀ k, 1 ≤ k → 0 < θ k) ∧
  (∀ k, 1 ≤ k → 0 < γ k ∧ γ k * L_f ≤ 1) ∧
  (∀ k, 1 ≤ k → γ (k + 1) / γ k ≤ θ (k + 1) ^ 2 / (θ k ^ 2 * (1 - θ (k + 1)))) ∧
  (∀ k, 1 ≤ k → γ k / γ (k + 1) ≤ 1 / (1 - θ (k + 1))) ∧
  Monotone (fun k : ℕ ↦ (γ (k + 1) / θ (k + 1)) ^ 2) ∧
  ∃ C : ℝ, ∀ k, 1 ≤ k → (γ k / θ k) ^ 2 ≤ C

/-- Characterization of `IsAdmissibleAPDFPParams`. -/
theorem isAdmissibleAPDFPParams_iff {L_f : ℝ} {θ γ : ℕ → ℝ} :
    IsAdmissibleAPDFPParams L_f θ γ ↔
      θ 1 = 1 ∧
      (∀ k, 1 ≤ k → 0 < θ k) ∧
      (∀ k, 1 ≤ k → 0 < γ k ∧ γ k * L_f ≤ 1) ∧
      (∀ k, 1 ≤ k → γ (k + 1) / γ k ≤ θ (k + 1) ^ 2 / (θ k ^ 2 * (1 - θ (k + 1)))) ∧
      (∀ k, 1 ≤ k → γ k / γ (k + 1) ≤ 1 / (1 - θ (k + 1))) ∧
      Monotone (fun k : ℕ ↦ (γ (k + 1) / θ (k + 1)) ^ 2) ∧
      ∃ C : ℝ, ∀ k, 1 ≤ k → (γ k / θ k) ^ 2 ≤ C := Iff.rfl

namespace IsAdmissibleAPDFPParams

/-- From `γ k / γ (k + 1) ≤ 1 / (1 - θ (k + 1))` and `0 < γ k, γ (k + 1)`, we automatically
obtain `θ (k + 1) < 1` for all `k ≥ 1`. -/
theorem theta_succ_lt_one {L_f : ℝ} {θ γ : ℕ → ℝ} (hp : IsAdmissibleAPDFPParams L_f θ γ)
    {k : ℕ} (hk : 1 ≤ k) : θ (k + 1) < 1 := by
  have hpos : 0 < γ k / γ (k + 1) := div_pos (hp.2.2.1 k hk).1 (hp.2.2.1 (k + 1) (by omega)).1
  have hle := hp.2.2.2.2.1 k hk
  have hinv : 0 < 1 / (1 - θ (k + 1)) := lt_of_lt_of_le hpos hle
  rw [one_div, inv_pos] at hinv
  linarith

/-- `θ k ≤ 1` for all `k ≥ 1`. -/
theorem theta_le_one {L_f : ℝ} {θ γ : ℕ → ℝ} (hp : IsAdmissibleAPDFPParams L_f θ γ)
    {k : ℕ} (hk : 1 ≤ k) : θ k ≤ 1 := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · exact hp.1.le
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    rw [show k = (m + 1) + 1 by omega]
    exact (hp.theta_succ_lt_one (by omega)).le

end IsAdmissibleAPDFPParams

private lemma apdfpIter_y_and_yAg_mem_conjDom {d r : ℕ}
    (grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (B : Matrix (Fin r) (Fin d) ℝ) {lam L_f : ℝ} (hlam_pos : 0 < lam)
    {θ γ : ℕ → ℝ} (hp : IsAdmissibleAPDFPParams L_f θ γ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (y₁ : EuclideanSpace ℝ (Fin r))
    (k : ℕ) (hk : 1 ≤ k) :
    (apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1)).y ∈ conjDom g ∧
    (apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1)).yAg ∈ conjDom g := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hs2 : apdfpIter grad_f g B lam θ γ x₁ y₁ 2 =
        apdfpStep grad_f g B lam (θ 1) (γ 1) ⟨x₁, y₁, x₁, y₁⟩ := by
      rw [apdfpIter_succ_of_one_le _ _ _ _ _ _ _ _ le_rfl, apdfpIter_one]
    have hy2 : (apdfpIter grad_f g B lam θ γ x₁ y₁ 2).y ∈ conjDom g := by
      rw [hs2]
      exact apdfpStep_y_mem_conjDom grad_f hg_conv hg_cont B hlam_pos
        (hp.2.1 1 le_rfl) (hp.2.2.1 1 le_rfl).1 _
    have hyAg2 : (apdfpIter grad_f g B lam θ γ x₁ y₁ 2).yAg =
        (apdfpIter grad_f g B lam θ γ x₁ y₁ 2).y := by
      rw [hs2, apdfpStep_yAg, hp.1, sub_self, zero_smul, one_smul, zero_add]
    exact ⟨hy2, hyAg2 ▸ hy2⟩
  | succ k hk ih =>
    have hs' : apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1 + 1) =
        apdfpStep grad_f g B lam (θ (k + 1)) (γ (k + 1))
          (apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1)) :=
      apdfpIter_succ_of_one_le grad_f g B lam θ γ x₁ y₁ (by omega)
    have hy' : (apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1 + 1)).y ∈ conjDom g := by
      rw [hs']
      exact apdfpStep_y_mem_conjDom grad_f hg_conv hg_cont B hlam_pos
        (hp.2.1 (k + 1) (by omega)) (hp.2.2.1 (k + 1) (by omega)).1 _
    have hyAg' : (apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1 + 1)).yAg =
        (1 - θ (k + 1)) • (apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1)).yAg +
          θ (k + 1) • (apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1 + 1)).y := by
      rw [hs', apdfpStep_yAg]
    refine ⟨hy', ?_⟩
    rw [hyAg']
    exact (convex_conjDom g) ih.2 hy' (sub_nonneg.mpr (hp.theta_le_one (by omega)))
      (hp.2.1 (k + 1) (by omega)).le (by ring)

private def upsilonSeq (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 1 => (θ (k + 1) / (θ k * (1 - θ (k + 1)))) * upsilonSeq θ k

private lemma upsilonSeq_one (θ : ℕ → ℝ) : upsilonSeq θ 1 = 1 := rfl

private lemma upsilonSeq_succ {θ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) :
    upsilonSeq θ (k + 1) = (θ (k + 1) / (θ k * (1 - θ (k + 1)))) * upsilonSeq θ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private lemma upsilonSeq_pos {L_f : ℝ} {θ γ : ℕ → ℝ} (hp : IsAdmissibleAPDFPParams L_f θ γ)
    {k : ℕ} (hk : 1 ≤ k) : 0 < upsilonSeq θ k := by
  induction k, hk using Nat.le_induction with
  | base => simp [upsilonSeq_one]
  | succ k hk ih =>
    rw [upsilonSeq_succ hk]
    have h1 := hp.theta_succ_lt_one hk
    have hθk := hp.2.1 k hk
    have hθk1 := hp.2.1 (k + 1) (by omega)
    positivity

private lemma upsilonSeq_rec_eq {L_f : ℝ} {θ γ : ℕ → ℝ} (hp : IsAdmissibleAPDFPParams L_f θ γ)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 / θ (k + 1) - 1) * upsilonSeq θ (k + 1) = upsilonSeq θ k / θ k := by
  rw [upsilonSeq_succ hk]
  have h1 : 1 - θ (k + 1) ≠ 0 := sub_ne_zero.mpr (hp.theta_succ_lt_one hk).ne'
  have hθk : θ k ≠ 0 := (hp.2.1 k hk).ne'
  have hθk1 : θ (k + 1) ≠ 0 := (hp.2.1 (k + 1) (by omega)).ne'
  field_simp

private lemma sum_weighted_diff_le {a u : ℕ → ℝ} {C Ω : ℝ} (ha_nn : ∀ i, 1 ≤ i → 0 ≤ a i)
    (ha_mono : ∀ i, 1 ≤ i → a i ≤ a (i + 1)) (ha_le : ∀ i, 1 ≤ i → a i ≤ C)
    (hu_nn : ∀ i, 1 ≤ i → 0 ≤ u i) (hu_le : ∀ i, 1 ≤ i → u i ≤ Ω) (hΩ : 0 ≤ Ω)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Ico 1 (k + 1), a i * (u i - u (i + 1)) ≤ C * Ω := by
  have hsum : ∀ n, 1 ≤ n →
      ∑ i ∈ Finset.Ico 1 (n + 1), a i * (u i - u (i + 1)) ≤ a n * Ω - a n * u (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton]
      have := mul_le_mul_of_nonneg_left (hu_le 1 le_rfl) (ha_nn 1 le_rfl)
      linarith
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      have hinc : 0 ≤ a (n + 1) - a n := sub_nonneg.mpr (ha_mono n hn)
      have hbound : (a (n + 1) - a n) * u (n + 1) ≤ (a (n + 1) - a n) * Ω :=
        mul_le_mul_of_nonneg_left (hu_le (n + 1) (by omega)) hinc
      linarith
  have hmain := hsum k hk
  have hdrop : 0 ≤ a k * u (k + 1) := mul_nonneg (ha_nn k hk) (hu_nn (k + 1) (by omega))
  have hC : a k * Ω ≤ C * Ω := mul_le_mul_of_nonneg_right (ha_le k hk) hΩ
  linarith

private lemma sum_telescoping_diff_weighted {w u : ℕ → ℝ} (hw_nn : ∀ i, 1 ≤ i → 0 ≤ w i)
    (hw_mono : ∀ i, 1 ≤ i → w i ≤ w (i + 1)) (hu_nn : ∀ i, 1 ≤ i → 0 ≤ u i)
    {Ω : ℝ} (hu_le : ∀ i, 1 ≤ i → u i ≤ Ω) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Ico 1 (k + 1), w i * (u i - u (i + 1)) ≤ w k * Ω := by
  have hsum : ∀ n, 1 ≤ n →
      ∑ i ∈ Finset.Ico 1 (n + 1), w i * (u i - u (i + 1)) ≤ w n * Ω - w n * u (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton]
      have := mul_le_mul_of_nonneg_left (hu_le 1 le_rfl) (hw_nn 1 le_rfl)
      linarith
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      have hinc : 0 ≤ w (n + 1) - w n := sub_nonneg.mpr (hw_mono n hn)
      have hbound : (w (n + 1) - w n) * u (n + 1) ≤ (w (n + 1) - w n) * Ω :=
        mul_le_mul_of_nonneg_left (hu_le (n + 1) (by omega)) hinc
      linarith
  have hdrop : 0 ≤ w k * u (k + 1) := mul_nonneg (hw_nn k hk) (hu_nn (k + 1) (by omega))
  linarith [hsum k hk]

/-- General convergence estimate for APDFP: under `0 < lam` with `lam * ρ_max(B Bᵀ) ≤ 1`,
admissible step-size sequences `θ, γ`, convex `L_f`-smooth `f`, convex `K`-Lipschitz `g`, and
nonempty bounded sets `B₁, B₂` with `B₂ ⊆ conjDom g` containing a saddle point, the partial
primal–dual gap at `(x_{k+1}^{ag}, y_{k+1}^{ag})` is bounded by
`(θ_k^2 / (2 γ_k)) Ω₁ + (γ_k / 2) (ρ_max(I - λ B Bᵀ) / λ) Ω₂` for constants `Ω₁, Ω₂ ≥ 0`
independent of `k`. -/
theorem theorem1_apdfp_convergence {d r : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_f : ℝ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} {K : ℝ≥0} (B : Matrix (Fin r) (Fin d) ℝ)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : HasLipschitzGrad L_f f grad_f)
    (hg_conv : ConvexOn ℝ univ g) (hg_lip : LipschitzWith K g)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam * rhoMax (isHermitian_mul_transpose B) ≤ 1)
    {θ γ : ℕ → ℝ} (hp : IsAdmissibleAPDFPParams L_f θ γ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (y₁ : EuclideanSpace ℝ (Fin r))
    {B₁ : Set (EuclideanSpace ℝ (Fin d))} {B₂ : Set (EuclideanSpace ℝ (Fin r))}
    (hB₁_ne : B₁.Nonempty) (hB₁_bdd : Bornology.IsBounded B₁)
    (hB₂_ne : B₂.Nonempty) (hB₂_bdd : Bornology.IsBounded B₂)
    (hB₂_dom : B₂ ⊆ conjDom g)
    (hsad : ∃ xHat ∈ B₁, ∃ yHat ∈ B₂, IsSaddlePoint f g B xHat yHat) :
    ∃ Ω₁ ≥ 0, ∃ Ω₂ ≥ 0, ∀ k ≥ 1,
      let s' := apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1)
      partialPrimalDualGap f g B B₁ B₂ s'.xAg s'.yAg ≤
        (θ k ^ 2 / (2 * γ k)) * Ω₁ +
        (γ k / 2) * (rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * Ω₂ := by
  set iter := apdfpIter grad_f g B lam θ γ x₁ y₁
  set M := metricMat B lam
  have hM_psd : M.PosSemidef := posSemidef_metricMat B hlam_pos hlam_le
  have hy_dom : ∀ k ≥ 1, (iter (k + 1)).y ∈ conjDom g ∧ (iter (k + 1)).yAg ∈ conjDom g :=
    fun k hk ↦ apdfpIter_y_and_yAg_mem_conjDom grad_f hg_conv hg_lip.continuous B hlam_pos hp
      x₁ y₁ k hk
  have hy_norm_le : ∀ i ≥ 2, ‖(iter i).y‖ ≤ K := fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hmem : (iter (m + 1 + 1)).y ∈ conjDom g := (hy_dom (m + 1) (by omega)).1
    exact norm_le_of_fenchelConjugate_coe_ne_top hg_lip hmem
  have hyk_ag_or : ∀ k ≥ 1, θ k = 1 ∨ (iter k).yAg ∈ conjDom g := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exact Or.inl hp.1
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
      exact Or.inr (hy_dom (m + 1) (by omega)).2
  -- Step 1: Uniform boundedness of `(iter i).x` and `(iter i).y`
  obtain ⟨xHat, _, yHat, hyHat_B₂, hsad_pt⟩ := hsad
  have hyHat_dom : yHat ∈ conjDom g := hB₂_dom hyHat_B₂
  set Ry_hat : ℝ := max ‖y₁ - yHat‖ (K + ‖yHat‖)
  have hy_hat_norm : ∀ i ≥ 1, ‖(iter i).y - yHat‖ ≤ Ry_hat := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hgt
    · exact le_max_left _ _
    · calc ‖(iter i).y - yHat‖ ≤ ‖(iter i).y‖ + ‖yHat‖ := norm_sub_le _ _
        _ ≤ K + ‖yHat‖ := add_le_add_left (hy_norm_le i (by omega)) _
        _ ≤ Ry_hat := le_max_right _ _
  set Ω_yHat : ℝ := (rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * Ry_hat ^ 2
  have hΩ_yHat_nn : 0 ≤ Ω_yHat :=
    mul_nonneg (div_nonneg (rhoMax_one_sub_smul_mul_transpose_nonneg B hlam_pos hlam_le)
      hlam_pos.le) (sq_nonneg _)
  have hy_M_le : ∀ i ≥ 1, matNormSq M ((iter i).y - yHat) ≤ Ω_yHat := fun i hi ↦ by
    calc matNormSq M ((iter i).y - yHat)
        ≤ (rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) *
            ‖(iter i).y - yHat‖ ^ 2 := matNormSq_metricMat_le B hlam_pos _
      _ ≤ (rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * Ry_hat ^ 2 := by
          gcongr
          · exact div_nonneg (rhoMax_one_sub_smul_mul_transpose_nonneg B hlam_pos hlam_le)
              hlam_pos.le
          · exact hy_hat_norm i hi
  obtain ⟨C, hC⟩ := hp.2.2.2.2.2.2
  have hstep1_rec : ∀ i ≥ 1,
      (2 * γ i / θ i ^ 2) * primalDualQ f g B ((iter (i + 1)).xAg, (iter (i + 1)).yAg)
          (xHat, yHat) ≤
        (if i = 1 then 0 else (2 * γ (i - 1) / θ (i - 1) ^ 2) *
          primalDualQ f g B ((iter i).xAg, (iter i).yAg) (xHat, yHat)) +
        (‖(iter i).x - xHat‖ ^ 2 - ‖(iter (i + 1)).x - xHat‖ ^ 2) +
        (γ i / θ i) ^ 2 * (matNormSq M ((iter i).y - yHat) -
          matNormSq M ((iter (i + 1)).y - yHat)) := by
    intro i hi
    have hθi_pos := hp.2.1 i hi
    have hθi_le := hp.theta_le_one hi
    have hγi_pos := (hp.2.2.1 i hi).1
    have hlm3 := lemma3_combined_estimate B hf_conv hf_lip hg_conv hg_lip hlam_pos
      θ γ x₁ y₁ hi hθi_pos hθi_le hγi_pos (hyk_ag_or i hi) hyHat_dom (z := (xHat, yHat))
    have hL_term : (θ i ^ 2 / 2) * ((γ i * L_f - 1) / γ i) * ‖(iter (i + 1)).x - (iter i).x‖ ^ 2 ≤
        0 := by
      have h1 : γ i * L_f - 1 ≤ 0 := sub_nonpos.mpr (hp.2.2.1 i hi).2
      have h2 : (γ i * L_f - 1) / γ i ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hγi_pos.le
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2) (sq_nonneg _)
    have hM_term : 0 ≤ matNormSq M ((iter (i + 1)).y - (iter i).y) := matNormSq_nonneg hM_psd _
    have hlm3' : primalDualQ f g B ((iter (i + 1)).xAg, (iter (i + 1)).yAg) (xHat, yHat) -
          (1 - θ i) * primalDualQ f g B ((iter i).xAg, (iter i).yAg) (xHat, yHat) ≤
        (θ i ^ 2 / (2 * γ i)) * (‖(iter i).x - xHat‖ ^ 2 - ‖(iter (i + 1)).x - xHat‖ ^ 2) +
        (γ i / 2) * (matNormSq M ((iter i).y - yHat) - matNormSq M ((iter (i + 1)).y - yHat)) := by
      linarith [mul_nonneg (by positivity : 0 ≤ γ i / 2) hM_term]
    have hscale : 0 < 2 * γ i / θ i ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlm3' hscale.le
    have hident1 : (2 * γ i / θ i ^ 2) * (θ i ^ 2 / (2 * γ i)) = 1 := by field_simp
    have hident2 : (2 * γ i / θ i ^ 2) * (γ i / 2) = (γ i / θ i) ^ 2 := by field_simp
    rw [mul_sub, mul_add] at hmul
    rw [← mul_assoc (2 * γ i / θ i ^ 2) (1 - θ i), ← mul_assoc (2 * γ i / θ i ^ 2)
      (θ i ^ 2 / (2 * γ i)), ← mul_assoc (2 * γ i / θ i ^ 2) (γ i / 2), hident1, one_mul,
      hident2] at hmul
    have hq_bound : (2 * γ i / θ i ^ 2) * (1 - θ i) *
          primalDualQ f g B ((iter i).xAg, (iter i).yAg) (xHat, yHat) ≤
        if i = 1 then 0 else (2 * γ (i - 1) / θ (i - 1) ^ 2) *
          primalDualQ f g B ((iter i).xAg, (iter i).yAg) (xHat, yHat) := by
      rcases eq_or_lt_of_le hi with rfl | hgt
      · simp [hp.1]
      · have hne1 : i ≠ 1 := by omega
        simp only [hne1, ↓reduceIte]
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
        have hi_eq : i = m + 1 + 1 := by omega
        have hm1 : 1 ≤ m + 1 := by omega
        have hcond2 := hp.2.2.2.1 (m + 1) hm1
        have h1m : 0 < 1 - θ (m + 1 + 1) := sub_pos.mpr (hp.theta_succ_lt_one hm1)
        have hγm : 0 < γ (m + 1) := (hp.2.2.1 (m + 1) hm1).1
        have hθm : 0 < θ (m + 1) := hp.2.1 (m + 1) hm1
        have hθm1 : 0 < θ (m + 1 + 1) := hp.2.1 (m + 1 + 1) (by omega)
        have hcoeff_le : 2 * γ i / θ i ^ 2 * (1 - θ i) ≤ 2 * γ (i - 1) / θ (i - 1) ^ 2 := by
          rw [hi_eq, show m + 1 + 1 - 1 = m + 1 by omega, div_mul_eq_mul_div]
          rw [div_le_div_iff₀ hγm (by positivity)] at hcond2
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hq_nn : 0 ≤ primalDualQ f g B ((iter i).xAg, (iter i).yAg) (xHat, yHat) := by
          rw [hi_eq]
          exact hsad_pt.primalDualQ_nonneg _ (hy_dom (m + 1) hm1).2
        exact mul_le_mul_of_nonneg_right hcoeff_le hq_nn
    linarith
  have hx_bound : ∀ k ≥ 1, ‖(iter (k + 1)).x - xHat‖ ^ 2 ≤ ‖x₁ - xHat‖ ^ 2 + C * Ω_yHat := by
    intro k hk
    have hq_sum : ∀ n, 1 ≤ n →
        (2 * γ n / θ n ^ 2) * primalDualQ f g B ((iter (n + 1)).xAg, (iter (n + 1)).yAg)
            (xHat, yHat) ≤
          ‖x₁ - xHat‖ ^ 2 - ‖(iter (n + 1)).x - xHat‖ ^ 2 +
            ∑ i ∈ Finset.Ico 1 (n + 1), (γ i / θ i) ^ 2 *
              (matNormSq M ((iter i).y - yHat) - matNormSq M ((iter (i + 1)).y - yHat)) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        simpa [iter] using hstep1_rec 1 le_rfl
      | succ n hn ih =>
        rw [Finset.sum_Ico_succ_top (by omega)]
        have hs := hstep1_rec (n + 1) (by omega)
        have hne1 : n + 1 ≠ 1 := by omega
        simp only [hne1, ↓reduceIte, Nat.add_sub_cancel] at hs
        linarith
    have hmain := hq_sum k hk
    have hq_nn : 0 ≤ (2 * γ k / θ k ^ 2) *
        primalDualQ f g B ((iter (k + 1)).xAg, (iter (k + 1)).yAg) (xHat, yHat) :=
      mul_nonneg (div_nonneg (mul_nonneg two_pos.le (hp.2.2.1 k hk).1.le) (sq_nonneg _))
        (hsad_pt.primalDualQ_nonneg _ (hy_dom k hk).2)
    have hysum : ∑ i ∈ Finset.Ico 1 (k + 1), (γ i / θ i) ^ 2 *
          (matNormSq M ((iter i).y - yHat) - matNormSq M ((iter (i + 1)).y - yHat)) ≤
        C * Ω_yHat := by
      refine sum_weighted_diff_le (fun _ _ ↦ sq_nonneg _) (fun i hi ↦ ?_) (fun i hi ↦ hC i hi)
        (fun i _ ↦ matNormSq_nonneg hM_psd _) hy_M_le hΩ_yHat_nn hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact hp.2.2.2.2.2.1 (Nat.le_succ m)
    linarith
  have hC_nn : 0 ≤ C := (sq_nonneg (γ 1 / θ 1)).trans (hC 1 le_rfl)
  set Rx_hat : ℝ := Real.sqrt (‖x₁ - xHat‖ ^ 2 + C * Ω_yHat)
  have hx_hat_norm : ∀ i ≥ 1, ‖(iter i).x - xHat‖ ≤ Rx_hat := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with rfl | hgt
    · rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      have h0 : 0 ≤ C * Ω_yHat := mul_nonneg hC_nn hΩ_yHat_nn
      change ‖(apdfpIter grad_f g B lam θ γ x₁ y₁ 1).x - xHat‖ ^ 2 ≤ ‖x₁ - xHat‖ ^ 2 + C * Ω_yHat
      rw [apdfpIter_one]
      linarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
      exact hx_bound (m + 1) (by omega)
  obtain ⟨R₁, hR₁⟩ := hB₁_bdd.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := hB₂_bdd.exists_norm_le
  set Ω₁ : ℝ := (Rx_hat + ‖xHat‖ + max R₁ 0) ^ 2
  set Ω₂ : ℝ := (Ry_hat + ‖yHat‖ + max R₂ 0) ^ 2
  refine ⟨Ω₁, sq_nonneg _, Ω₂, sq_nonneg _, fun k hk ↦ ?_⟩
  -- Step 2: Convergence rate via `Υ_k`
  have hx_diff_sq : ∀ i ≥ 1, ∀ x ∈ B₁, ‖(iter i).x - x‖ ^ 2 ≤ Ω₁ := fun i hi x hx ↦ by
    have htri : ‖(iter i).x - x‖ ≤ Rx_hat + ‖xHat‖ + max R₁ 0 := by
      have h1 : ‖xHat‖ + ‖x‖ ≤ ‖xHat‖ + max R₁ 0 :=
        add_le_add_right ((hR₁ x hx).trans (le_max_left _ _)) _
      have h2 : ‖xHat - x‖ ≤ ‖xHat‖ + ‖x‖ := norm_sub_le _ _
      calc ‖(iter i).x - x‖ = ‖((iter i).x - xHat) + (xHat - x)‖ := by abel_nf
        _ ≤ ‖(iter i).x - xHat‖ + ‖xHat - x‖ := norm_add_le _ _
        _ ≤ Rx_hat + (‖xHat‖ + max R₁ 0) := add_le_add (hx_hat_norm i hi) (h2.trans h1)
        _ = Rx_hat + ‖xHat‖ + max R₁ 0 := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hy_diff_sq : ∀ i ≥ 1, ∀ y ∈ B₂, ‖(iter i).y - y‖ ^ 2 ≤ Ω₂ := fun i hi y hy ↦ by
    have htri : ‖(iter i).y - y‖ ≤ Ry_hat + ‖yHat‖ + max R₂ 0 := by
      have h1 : ‖yHat‖ + ‖y‖ ≤ ‖yHat‖ + max R₂ 0 :=
        add_le_add_right ((hR₂ y hy).trans (le_max_left _ _)) _
      have h2 : ‖yHat - y‖ ≤ ‖yHat‖ + ‖y‖ := norm_sub_le _ _
      calc ‖(iter i).y - y‖ = ‖((iter i).y - yHat) + (yHat - y)‖ := by abel_nf
        _ ≤ ‖(iter i).y - yHat‖ + ‖yHat - y‖ := norm_add_le _ _
        _ ≤ Ry_hat + (‖yHat‖ + max R₂ 0) := add_le_add (hy_hat_norm i hi) (h2.trans h1)
        _ = Ry_hat + ‖yHat‖ + max R₂ 0 := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hy_M_bound : ∀ i ≥ 1, ∀ y ∈ B₂, matNormSq M ((iter i).y - y) ≤
      (rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * Ω₂ := fun i hi y hy ↦ by
    calc matNormSq M ((iter i).y - y)
        ≤ (rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * ‖(iter i).y - y‖ ^ 2 :=
          matNormSq_metricMat_le B hlam_pos _
      _ ≤ (rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * Ω₂ := by
          gcongr
          · exact div_nonneg (rhoMax_one_sub_smul_mul_transpose_nonneg B hlam_pos hlam_le)
              hlam_pos.le
          · exact hy_diff_sq i hi y hy
  have hQ_point : ∀ z ∈ B₁ ×ˢ B₂,
      primalDualQ f g B ((iter (k + 1)).xAg, (iter (k + 1)).yAg) z ≤
        (θ k ^ 2 / (2 * γ k)) * Ω₁ +
        (γ k / 2) * (rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * Ω₂ := by
    intro ⟨x, y⟩ ⟨hx, hy⟩
    have hstep2_rec : ∀ i ≥ 1,
        (1 / θ (i + 1) - 1) * upsilonSeq θ (i + 1) *
            primalDualQ f g B ((iter (i + 1)).xAg, (iter (i + 1)).yAg) (x, y) -
          (1 / θ i - 1) * upsilonSeq θ i *
            primalDualQ f g B ((iter i).xAg, (iter i).yAg) (x, y) ≤
          (θ i * upsilonSeq θ i / (2 * γ i)) *
            (‖(iter i).x - x‖ ^ 2 - ‖(iter (i + 1)).x - x‖ ^ 2) +
          (γ i * upsilonSeq θ i / (2 * θ i)) *
            (matNormSq M ((iter i).y - y) - matNormSq M ((iter (i + 1)).y - y)) := by
      intro i hi
      have hθi_pos := hp.2.1 i hi
      have hθi_le := hp.theta_le_one hi
      have hγi_pos := (hp.2.2.1 i hi).1
      have hUps_pos := upsilonSeq_pos hp hi
      have hlm3 := lemma3_combined_estimate B hf_conv hf_lip hg_conv hg_lip hlam_pos
        θ γ x₁ y₁ hi hθi_pos hθi_le hγi_pos (hyk_ag_or i hi) (hB₂_dom hy) (z := (x, y))
      have hL_term : (θ i ^ 2 / 2) * ((γ i * L_f - 1) / γ i) * ‖(iter (i + 1)).x - (iter i).x‖ ^ 2 ≤
          0 := by
        have h1 : γ i * L_f - 1 ≤ 0 := sub_nonpos.mpr (hp.2.2.1 i hi).2
        have h2 : (γ i * L_f - 1) / γ i ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hγi_pos.le
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2) (sq_nonneg _)
      have hM_term : 0 ≤ matNormSq M ((iter (i + 1)).y - (iter i).y) := matNormSq_nonneg hM_psd _
      have hlm3' : primalDualQ f g B ((iter (i + 1)).xAg, (iter (i + 1)).yAg) (x, y) -
            (1 - θ i) * primalDualQ f g B ((iter i).xAg, (iter i).yAg) (x, y) ≤
          (θ i ^ 2 / (2 * γ i)) * (‖(iter i).x - x‖ ^ 2 - ‖(iter (i + 1)).x - x‖ ^ 2) +
          (γ i / 2) * (matNormSq M ((iter i).y - y) - matNormSq M ((iter (i + 1)).y - y)) := by
        linarith [mul_nonneg (by positivity : 0 ≤ γ i / 2) hM_term]
      have hscale : 0 ≤ upsilonSeq θ i / θ i := div_nonneg hUps_pos.le hθi_pos.le
      have hmul := mul_le_mul_of_nonneg_left hlm3' hscale
      have hid1 : (upsilonSeq θ i / θ i) * (1 - θ i) = (1 / θ i - 1) * upsilonSeq θ i := by
        have : θ i ≠ 0 := hθi_pos.ne'
        field_simp
      have hid2 :
          (upsilonSeq θ i / θ i) * (θ i ^ 2 / (2 * γ i)) = θ i * upsilonSeq θ i / (2 * γ i) := by
        have : θ i ≠ 0 := hθi_pos.ne'
        field_simp
      have hid3 : (upsilonSeq θ i / θ i) * (γ i / 2) = γ i * upsilonSeq θ i / (2 * θ i) := by
        ring
      rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hid1, hid2, hid3,
        ← upsilonSeq_rec_eq hp hi] at hmul
      exact hmul
    have htele : (upsilonSeq θ k / θ k) *
          primalDualQ f g B ((iter (k + 1)).xAg, (iter (k + 1)).yAg) (x, y) ≤
        ∑ i ∈ Finset.Ico 1 (k + 1), (θ i * upsilonSeq θ i / (2 * γ i)) *
          (‖(iter i).x - x‖ ^ 2 - ‖(iter (i + 1)).x - x‖ ^ 2) +
        ∑ i ∈ Finset.Ico 1 (k + 1), (γ i * upsilonSeq θ i / (2 * θ i)) *
          (matNormSq M ((iter i).y - y) - matNormSq M ((iter (i + 1)).y - y)) := by
      have hsum_rec : ∀ n, 1 ≤ n →
          (1 / θ (n + 1) - 1) * upsilonSeq θ (n + 1) *
              primalDualQ f g B ((iter (n + 1)).xAg, (iter (n + 1)).yAg) (x, y) ≤
            ∑ i ∈ Finset.Ico 1 (n + 1), (θ i * upsilonSeq θ i / (2 * γ i)) *
              (‖(iter i).x - x‖ ^ 2 - ‖(iter (i + 1)).x - x‖ ^ 2) +
            ∑ i ∈ Finset.Ico 1 (n + 1), (γ i * upsilonSeq θ i / (2 * θ i)) *
              (matNormSq M ((iter i).y - y) - matNormSq M ((iter (i + 1)).y - y)) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base =>
          have hs := hstep2_rec 1 le_rfl
          rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton,
            Finset.sum_singleton]
          simp only [hp.1, div_one, sub_self, zero_mul, sub_zero] at hs ⊢
          exact hs
        | succ n hn ih =>
          have hs := hstep2_rec (n + 1) (by omega)
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
            Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
          linarith
      have hm := hsum_rec k hk
      rwa [upsilonSeq_rec_eq hp hk] at hm
    have hwx_mono : ∀ i, 1 ≤ i →
        θ i * upsilonSeq θ i / (2 * γ i) ≤ θ (i + 1) * upsilonSeq θ (i + 1) / (2 * γ (i + 1)) := by
      intro i hi
      have hcond2 := hp.2.2.2.1 i hi
      have h1m : 0 < 1 - θ (i + 1) := sub_pos.mpr (hp.theta_succ_lt_one hi)
      have hγi : 0 < γ i := (hp.2.2.1 i hi).1
      have hγi1 : 0 < γ (i + 1) := (hp.2.2.1 (i + 1) (by omega)).1
      have hθi : 0 < θ i := hp.2.1 i hi
      have hθi1 : 0 < θ (i + 1) := hp.2.1 (i + 1) (by omega)
      have hUps : 0 < upsilonSeq θ i := upsilonSeq_pos hp hi
      rw [upsilonSeq_succ hi]
      have hle_prod : θ i * γ (i + 1) ≤ (θ (i + 1) ^ 2 / (θ i * (1 - θ (i + 1)))) * γ i := by
        rw [div_le_div_iff₀ hγi (by positivity)] at hcond2
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc θ i * upsilonSeq θ i * (2 * γ (i + 1))
          = 2 * upsilonSeq θ i * (θ i * γ (i + 1)) := by ring
        _ ≤ 2 * upsilonSeq θ i * ((θ (i + 1) ^ 2 / (θ i * (1 - θ (i + 1)))) * γ i) :=
            mul_le_mul_of_nonneg_left hle_prod (by positivity)
        _ = θ (i + 1) * (θ (i + 1) / (θ i * (1 - θ (i + 1))) * upsilonSeq θ i) * (2 * γ i) := by
            ring
    have hwy_mono : ∀ i, 1 ≤ i →
        γ i * upsilonSeq θ i / (2 * θ i) ≤ γ (i + 1) * upsilonSeq θ (i + 1) / (2 * θ (i + 1)) := by
      intro i hi
      have hcond3 := hp.2.2.2.2.1 i hi
      have h1m : 0 < 1 - θ (i + 1) := sub_pos.mpr (hp.theta_succ_lt_one hi)
      have hγi : 0 < γ i := (hp.2.2.1 i hi).1
      have hγi1 : 0 < γ (i + 1) := (hp.2.2.1 (i + 1) (by omega)).1
      have hθi : 0 < θ i := hp.2.1 i hi
      have hθi1 : 0 < θ (i + 1) := hp.2.1 (i + 1) (by omega)
      have hUps : 0 < upsilonSeq θ i := upsilonSeq_pos hp hi
      rw [upsilonSeq_succ hi]
      rw [div_le_div_iff₀ hγi1 h1m] at hcond3
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hclean :
          γ (i + 1) * (θ (i + 1) / (θ i * (1 - θ (i + 1))) * upsilonSeq θ i) * (2 * θ i) =
          γ (i + 1) * (2 * θ (i + 1) * upsilonSeq θ i / (1 - θ (i + 1))) := by
        have : θ i ≠ 0 := hθi.ne'
        field_simp
      rw [hclean, ← mul_div_assoc, le_div_iff₀ h1m]
      nlinarith [mul_pos hθi1 hUps]
    have hsum_x : ∑ i ∈ Finset.Ico 1 (k + 1), (θ i * upsilonSeq θ i / (2 * γ i)) *
          (‖(iter i).x - x‖ ^ 2 - ‖(iter (i + 1)).x - x‖ ^ 2) ≤
        (θ k * upsilonSeq θ k / (2 * γ k)) * Ω₁ :=
      sum_telescoping_diff_weighted (fun i hi ↦ by
          have := hp.2.1 i hi; have := (hp.2.2.1 i hi).1; have := upsilonSeq_pos hp hi; positivity)
        hwx_mono (fun _ _ ↦ sq_nonneg _) (fun i hi ↦ hx_diff_sq i hi x hx) hk
    have hsum_y : ∑ i ∈ Finset.Ico 1 (k + 1), (γ i * upsilonSeq θ i / (2 * θ i)) *
          (matNormSq M ((iter i).y - y) - matNormSq M ((iter (i + 1)).y - y)) ≤
        (γ k * upsilonSeq θ k / (2 * θ k)) *
          ((rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * Ω₂) :=
      sum_telescoping_diff_weighted (fun i hi ↦ by
          have := hp.2.1 i hi; have := (hp.2.2.1 i hi).1; have := upsilonSeq_pos hp hi; positivity)
        hwy_mono (fun _ _ ↦ matNormSq_nonneg hM_psd _) (fun i hi ↦ hy_M_bound i hi y hy) hk
    have hcomb : (upsilonSeq θ k / θ k) *
          primalDualQ f g B ((iter (k + 1)).xAg, (iter (k + 1)).yAg) (x, y) ≤
        (θ k * upsilonSeq θ k / (2 * γ k)) * Ω₁ +
        (γ k * upsilonSeq θ k / (2 * θ k)) *
          ((rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * Ω₂) := by
      linarith
    have hUps_div_pos : 0 < upsilonSeq θ k / θ k := div_pos (upsilonSeq_pos hp hk) (hp.2.1 k hk)
    have hdiv := div_le_div_of_nonneg_right hcomb hUps_div_pos.le
    have hlhs : (upsilonSeq θ k / θ k) *
          primalDualQ f g B ((iter (k + 1)).xAg, (iter (k + 1)).yAg) (x, y) /
          (upsilonSeq θ k / θ k) =
        primalDualQ f g B ((iter (k + 1)).xAg, (iter (k + 1)).yAg) (x, y) := by
      exact mul_div_cancel_left₀ _ hUps_div_pos.ne'
    have hrhs1 : (θ k * upsilonSeq θ k / (2 * γ k)) * Ω₁ / (upsilonSeq θ k / θ k) =
        (θ k ^ 2 / (2 * γ k)) * Ω₁ := by
      have : upsilonSeq θ k ≠ 0 := (upsilonSeq_pos hp hk).ne'
      have : θ k ≠ 0 := (hp.2.1 k hk).ne'
      have : γ k ≠ 0 := (hp.2.2.1 k hk).1.ne'
      field_simp
    have hrhs2 : (γ k * upsilonSeq θ k / (2 * θ k)) *
          ((rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * Ω₂) /
          (upsilonSeq θ k / θ k) =
        (γ k / 2) * (rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * Ω₂ := by
      have : upsilonSeq θ k ≠ 0 := (upsilonSeq_pos hp hk).ne'
      have : θ k ≠ 0 := (hp.2.1 k hk).ne'
      field_simp
    rw [hlhs, add_div, hrhs1, hrhs2] at hdiv
    exact hdiv
  have hne : {t : ℝ | ∃ z ∈ B₁ ×ˢ B₂,
      primalDualQ f g B ((iter (k + 1)).xAg, (iter (k + 1)).yAg) z = t}.Nonempty :=
    let ⟨x₀, hx₀⟩ := hB₁_ne; let ⟨y₀, hy₀⟩ := hB₂_ne; ⟨_, ⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, rfl⟩
  refine csSup_le hne ?_
  rintro t ⟨z, hz, rfl⟩
  exact hQ_point z hz

/-- Explicit step-size schedule `θ_k = 2 / (k + 1)` and `γ_k = 1 / (L_f + c k)` (`0 < c < L_f`)
satisfies `IsAdmissibleAPDFPParams` and yields the `O(L_f / k^2)` accelerated partial primal–dual
gap rate. -/
theorem corollary1_apdfp_rate {d r : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L_f c : ℝ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} {K : ℝ≥0} (B : Matrix (Fin r) (Fin d) ℝ)
    (hf_conv : ConvexOn ℝ univ f) (hf_lip : HasLipschitzGrad L_f f grad_f)
    (hg_conv : ConvexOn ℝ univ g) (hg_lip : LipschitzWith K g)
    (hc_pos : 0 < c) (hc_lt : c < L_f)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam * rhoMax (isHermitian_mul_transpose B) ≤ 1)
    (x₁ : EuclideanSpace ℝ (Fin d)) (y₁ : EuclideanSpace ℝ (Fin r))
    {B₁ : Set (EuclideanSpace ℝ (Fin d))} {B₂ : Set (EuclideanSpace ℝ (Fin r))}
    (hB₁_ne : B₁.Nonempty) (hB₁_bdd : Bornology.IsBounded B₁)
    (hB₂_ne : B₂.Nonempty) (hB₂_bdd : Bornology.IsBounded B₂)
    (hB₂_dom : B₂ ⊆ conjDom g)
    (hsad : ∃ xHat ∈ B₁, ∃ yHat ∈ B₂, IsSaddlePoint f g B xHat yHat) :
    let θ : ℕ → ℝ := fun k ↦ 2 / ((k : ℝ) + 1)
    let γ : ℕ → ℝ := fun k ↦ 1 / (L_f + c * (k : ℝ))
    IsAdmissibleAPDFPParams L_f θ γ ∧
      ∃ Ω₁ ≥ 0, ∃ Ω₂ ≥ 0, ∀ k ≥ 1,
        let s' := apdfpIter grad_f g B lam θ γ x₁ y₁ (k + 1)
        partialPrimalDualGap f g B B₁ B₂ s'.xAg s'.yAg ≤
          (2 * L_f / ((k : ℝ) + 1) ^ 2) * Ω₁ +
          (2 * c * (k : ℝ) / ((k : ℝ) + 1) ^ 2) * Ω₁ +
          (1 / (2 * (L_f + c * (k : ℝ)))) *
            (rhoMax (isHermitian_one_sub_smul_mul_transpose B lam) / lam) * Ω₂ := by
  intro θ γ
  have hL_pos : 0 < L_f := hc_pos.trans hc_lt
  have hadm : IsAdmissibleAPDFPParams L_f θ γ := by
    refine ⟨by simp [θ]; norm_num, fun k hk ↦ by simp only [θ]; positivity, fun k hk ↦ ?_,
      fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, ⟨1 / (4 * c ^ 2), fun k hk ↦ ?_⟩⟩
    · refine ⟨by simp only [γ]; positivity, ?_⟩
      simp only [γ, one_div]
      rw [inv_mul_le_one₀ (by positivity)]
      have hck : 0 ≤ c * (k : ℝ) := by positivity
      linarith
    · simp only [θ, γ, Nat.cast_add, Nat.cast_one]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have h1m : 1 - 2 / ((k : ℝ) + 1 + 1) = (k : ℝ) / ((k : ℝ) + 2) := by
        field_simp; ring
      rw [h1m]
      have hlhs :
          1 / (L_f + c * ((k : ℝ) + 1)) / (1 / (L_f + c * (k : ℝ))) =
          (L_f + c * (k : ℝ)) / (L_f + c * ((k : ℝ) + 1)) := by
        field_simp
      have hrhs :
          (2 / ((k : ℝ) + 1 + 1)) ^ 2 /
            ((2 / ((k : ℝ) + 1)) ^ 2 * ((k : ℝ) / ((k : ℝ) + 2))) =
          ((k : ℝ) + 1) ^ 2 / ((k : ℝ) * ((k : ℝ) + 2)) := by
        field_simp; ring
      rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · simp only [θ, γ, Nat.cast_add, Nat.cast_one]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have h1m : 1 - 2 / ((k : ℝ) + 1 + 1) = (k : ℝ) / ((k : ℝ) + 2) := by
        field_simp; ring
      have hlhs :
          1 / (L_f + c * (k : ℝ)) / (1 / (L_f + c * ((k : ℝ) + 1))) =
          (L_f + c * ((k : ℝ) + 1)) / (L_f + c * (k : ℝ)) := by
        field_simp
      rw [h1m, one_div_div, hlhs, div_le_div_iff₀ (by positivity) hk_pos]
      nlinarith
    · intro m n hmn
      have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      have hn1 : 0 < (n : ℝ) + 1 := by positivity
      have hstep : ∀ j : ℕ,
          (γ (j + 1) / θ (j + 1)) ^ 2 = (((j : ℝ) + 2) / (2 * (L_f + c * ((j : ℝ) + 1)))) ^ 2 := by
        intro j
        simp only [θ, γ, Nat.cast_add, Nat.cast_one]
        congr 1
        field_simp; ring
      change (γ (m + 1) / θ (m + 1)) ^ 2 ≤ (γ (n + 1) / θ (n + 1)) ^ 2
      rw [hstep m, hstep n]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sub_pos.mpr hc_lt]
    · have hratio : γ k / θ k = ((k : ℝ) + 1) / (2 * (L_f + c * (k : ℝ))) := by
        simp only [θ, γ]
        field_simp
      rw [hratio, div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hle : c * ((k : ℝ) + 1) ≤ L_f + c * (k : ℝ) := by linarith
      have hsq : c ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ (L_f + c * (k : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ c * ((k : ℝ) + 1)) hle 2
        linarith [show (c * ((k : ℝ) + 1)) ^ 2 = c ^ 2 * ((k : ℝ) + 1) ^ 2 by ring]
      nlinarith
  refine ⟨hadm, ?_⟩
  obtain ⟨Ω₁, hΩ₁, Ω₂, hΩ₂, hbound⟩ := theorem1_apdfp_convergence B hf_conv hf_lip hg_conv hg_lip
    hlam_pos hlam_le hadm x₁ y₁ hB₁_ne hB₁_bdd hB₂_ne hB₂_bdd hB₂_dom hsad
  refine ⟨Ω₁, hΩ₁, Ω₂, hΩ₂, fun k hk ↦ ?_⟩
  have hk_bound := hbound k hk
  have h1 : (θ k ^ 2 / (2 * γ k)) * Ω₁ =
      (2 * L_f / ((k : ℝ) + 1) ^ 2) * Ω₁ + (2 * c * (k : ℝ) / ((k : ℝ) + 1) ^ 2) * Ω₁ := by
    simp only [θ, γ]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hden : L_f + c * (k : ℝ) ≠ 0 := by positivity
    field_simp
  have h2 : γ k / 2 = 1 / (2 * (L_f + c * (k : ℝ))) := by
    simp only [γ]; field_simp
  rw [h1, h2] at hk_bound
  exact hk_bound

end ConvergenceTheorems

end Papers.arxiv_2511_00385

end
