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

public import Papers.arxiv_2508_04347.HilbertConvexity

/-!
# Numerical Radius Equalities and Adjoint Duality on Hilbert Spaces

This module formalizes Remark 6.5 and the second half of Section 6 of Damian Kołaczek and
Vladimir Müller, *Real linear operators and numerical ranges* (`arXiv:2508.04347v1`):
* **Remark 6.5**: circlet operators `Φ_{α,β}(z) = α z + β z̄` on `ℂ`, whose numerical range is the
  circle `{z | ‖z - α‖ = ‖β‖}` and is convex if and only if `β = 0`.
* Self-adjoint / skew-adjoint decomposition `A = A₁ + A₂` of antilinear operators
  (`A₁ = (A + A^*)/2`, `A₂ = (A - A^*)/2`) and invariance `W(T + A) = W(T + A₁)`.
* **Theorem 6.6** (`main.tex:1167-1169`): `w(Φ) = ‖Φ‖` whenever `Φ^* = Φ`.
* **Corollary 6.7** (`main.tex:1207-1213`): `W(A) = W((A + A^*)/2)` and `w(A) = ‖A + A^*‖ / 2`.
* **Theorem 6.8** (`main.tex:1219-1225`): `r(Φ) = w(Φ) = ‖Φ‖` whenever `w(Φ) = ‖Φ‖` (in particular
  when `Φ^* = Φ`).
* **Theorem 6.9**: four-way equivalence between `w(A) = ‖A‖`, `‖A‖ = ‖A₁‖`,
  `{z | ‖z‖ = ‖A‖} ⊆ σ_{ap}(A)`, and `{z | ‖z‖ = ‖A‖} ⊆ σ_{ap}(A₁)`.
* **Theorem 6.10**: `‖A₁‖ ∈ σ_p(A₁) ↔ W(A) = {z | ‖z‖ ≤ ‖A₁‖}`.
* **Theorem 6.11**: the two-sided norm-radius inequality
  `‖T + A₁‖ / 2 ≤ ‖T + 2 A₁‖ / 2 ≤ w(T + A₁) = w(T + A) ≤ ‖T + A₁‖`.
* **Proposition 6.12**: `W(Φ^*) = star '' W(Φ)` for every continuous real-linear operator `Φ`.

## Source correspondence

* `main.tex` (`arXiv:2508.04347v1`, Sections 6 and 7).
-/

public section

namespace Papers.arxiv_2508_04347

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Interval Real

/-! ### Basic numerical radius bounds and self-adjoint / skew-adjoint antilinear parts -/

section RadiusAndDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma hilbertNumericalRadius_nonneg (Φ : H →L[ℝ] H) :
    0 ≤ hilbertNumericalRadius Φ := by
  rw [hilbertNumericalRadius_def]
  by_cases hne : (hilbertNumericalRange Φ).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hbdd : BddAbove (norm '' hilbertNumericalRange Φ) := by
      refine ⟨‖Φ‖, ?_⟩
      rintro _ ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      calc ‖inner ℂ x (Φ x)‖ ≤ ‖x‖ * ‖Φ x‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖Φ‖ * ‖x‖) := mul_le_mul (le_of_eq hx) (Φ.le_opNorm x) (norm_nonneg _) zero_le_one
        _ = ‖Φ‖ := by rw [hx]; ring
    exact (norm_nonneg z).trans (le_csSup hbdd ⟨z, hz, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.image_empty, Real.sSup_empty]

lemma bddAbove_norm_image_hilbertNumericalRange (Φ : H →L[ℝ] H) :
    BddAbove (norm '' hilbertNumericalRange Φ) := by
  refine ⟨‖Φ‖, ?_⟩
  rintro _ ⟨z, ⟨x, hx, rfl⟩, rfl⟩
  calc ‖inner ℂ x (Φ x)‖ ≤ ‖x‖ * ‖Φ x‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖Φ‖ * ‖x‖) := mul_le_mul (le_of_eq hx) (Φ.le_opNorm x) (norm_nonneg _) zero_le_one
    _ = ‖Φ‖ := by rw [hx]; ring

/-- `w(Φ) ≤ ‖Φ‖` for every continuous real-linear operator `Φ : H →L[ℝ] H`. -/
theorem hilbertNumericalRadius_le_opNorm (Φ : H →L[ℝ] H) :
    hilbertNumericalRadius Φ ≤ ‖Φ‖ := by
  rw [hilbertNumericalRadius_def]
  by_cases hne : (hilbertNumericalRange Φ).Nonempty
  · refine csSup_le (hne.image norm) ?_
    rintro _ ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    calc ‖inner ℂ x (Φ x)‖ ≤ ‖x‖ * ‖Φ x‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖Φ‖ * ‖x‖) := mul_le_mul (le_of_eq hx) (Φ.le_opNorm x) (norm_nonneg _) zero_le_one
      _ = ‖Φ‖ := by rw [hx]; ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.image_empty, Real.sSup_empty]
    exact norm_nonneg Φ

lemma norm_inner_apply_self_le_hilbertNumericalRadius (Φ : H →L[ℝ] H) (x : H) :
    ‖inner ℂ x (Φ x)‖ ≤ hilbertNumericalRadius Φ * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : H := (‖x‖⁻¹ : ℝ) • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hscale : inner ℂ x (Φ x) = ((‖x‖ ^ 2 : ℝ) : ℂ) * inner ℂ u (Φ u) := by
      have hΦu : Φ u = (‖x‖⁻¹ : ℝ) • Φ x := Φ.map_smul _ _
      dsimp only [u]
      rw [hΦu, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hx_pos.ne']
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hilbertNumericalRadius_def]
    exact le_csSup (bddAbove_norm_image_hilbertNumericalRange Φ)
      ⟨inner ℂ u (Φ u), ⟨u, hu_norm, rfl⟩, rfl⟩

variable [CompleteSpace H]

/-- The self-adjoint antilinear part `A₁ = (A + A^*) / 2` of `A : H →L⋆[ℂ] H`. -/
noncomputable def antilinearRealPart (A : H →L⋆[ℂ] H) : H →L⋆[ℂ] H :=
  ((1 / 2 : ℝ) : ℂ) • (A + hilbertAntilinearAdjoint A)

/-- The skew-adjoint antilinear part `A₂ = (A - A^*) / 2` of `A : H →L⋆[ℂ] H`. -/
noncomputable def antilinearImagPart (A : H →L⋆[ℂ] H) : H →L⋆[ℂ] H :=
  ((1 / 2 : ℝ) : ℂ) • (A - hilbertAntilinearAdjoint A)

lemma antilinearRealPart_add_antilinearImagPart (A : H →L⋆[ℂ] H) :
    antilinearRealPart A + antilinearImagPart A = A := by
  ext x
  simp only [antilinearRealPart, antilinearImagPart, add_apply, smul_apply, sub_apply]
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ (A x), smul_smul]
  norm_num

@[simp]
lemma hilbertAntilinearAdjoint_antilinearRealPart (A : H →L⋆[ℂ] H) :
    hilbertAntilinearAdjoint (antilinearRealPart A) = antilinearRealPart A := by
  ext y
  refine ext_inner_left ℂ fun x ↦ ?_
  dsimp only [antilinearRealPart]
  simp only [smul_apply, add_apply, inner_smul_right, inner_add_right,
    inner_hilbertAntilinearAdjoint_right, add_comm]

@[simp]
lemma hilbertAntilinearAdjoint_antilinearImagPart (A : H →L⋆[ℂ] H) :
    hilbertAntilinearAdjoint (antilinearImagPart A) = -antilinearImagPart A := by
  ext y
  refine ext_inner_left ℂ fun x ↦ ?_
  dsimp only [antilinearImagPart]
  simp only [smul_apply, sub_apply, neg_apply, inner_smul_right, inner_sub_right,
    inner_neg_right, inner_hilbertAntilinearAdjoint_right]
  ring

lemma inner_self_eq_zero_of_hilbertAntilinearAdjoint_eq_neg {B : H →L⋆[ℂ] H}
    (hB : hilbertAntilinearAdjoint B = -B) (x : H) :
    inner ℂ x (B x) = 0 := by
  have h1 : inner ℂ x (B x) = -inner ℂ x (B x) := by
    calc inner ℂ x (B x) = inner ℂ x (hilbertAntilinearAdjoint B x) :=
          (inner_hilbertAntilinearAdjoint_right B x x).symm
      _ = inner ℂ x (-B x) := by rw [hB]; rfl
      _ = -inner ℂ x (B x) := inner_neg_right _ _
  have h2 : (2 : ℂ) * inner ℂ x (B x) = 0 := by
    calc (2 : ℂ) * inner ℂ x (B x) = inner ℂ x (B x) + inner ℂ x (B x) := two_mul _
      _ = inner ℂ x (B x) + (-inner ℂ x (B x)) := congrArg (inner ℂ x (B x) + ·) h1
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma inner_self_antilinear_eq_antilinearRealPart (A : H →L⋆[ℂ] H) (x : H) :
    inner ℂ x (A x) = inner ℂ x (antilinearRealPart A x) := by
  have hdecomp := antilinearRealPart_add_antilinearImagPart A
  calc inner ℂ x (A x) = inner ℂ x ((antilinearRealPart A + antilinearImagPart A) x) := by
        rw [hdecomp]
    _ = inner ℂ x (antilinearRealPart A x) + inner ℂ x (antilinearImagPart A x) :=
        inner_add_right _ _ _
    _ = inner ℂ x (antilinearRealPart A x) + 0 := by
        rw [inner_self_eq_zero_of_hilbertAntilinearAdjoint_eq_neg
          (hilbertAntilinearAdjoint_antilinearImagPart A)]
    _ = inner ℂ x (antilinearRealPart A x) := add_zero _

end RadiusAndDecomposition

/-! ### Theorem 6.6, Corollary 6.7, Theorem 6.8, Theorem 6.9, Theorem 6.10, Theorem 6.11 -/

section HilbertRadiusTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Theorem 6.6** (`main.tex:1167-1169`): if `Φ : H →L[ℝ] H` is self-adjoint
(`hilbertRealAdjoint Φ = Φ`), then `w(Φ) = ‖Φ‖`. -/
theorem hilbertNumericalRadius_eq_opNorm_of_isSelfAdjoint {Φ : H →L[ℝ] H}
    (hΦ : hilbertRealAdjoint Φ = Φ) :
    hilbertNumericalRadius Φ = ‖Φ‖ := by
  refine le_antisymm (hilbertNumericalRadius_le_opNorm Φ) ?_
  have hdecomp := eq_complexLinearPart_add_complexAntilinearPart Φ
  set T : H →L[ℂ] H := Φ.complexLinearPart
  set A : H →L⋆[ℂ] H := Φ.complexAntilinearPart
  have hTA_adj : ContinuousLinearMap.adjoint T = T ∧ hilbertAntilinearAdjoint A = A := by
    have h1 : hilbertRealAdjoint (T.restrictScalars ℝ + antilinearToReal A) =
        T.restrictScalars ℝ + antilinearToReal A := by
      rwa [← hdecomp]
    rw [hilbertRealAdjoint_linear_add_antilinear] at h1
    have huniq := (existsUnique_linear_add_antilinear
      (T.restrictScalars ℝ + antilinearToReal A)).unique
      (y₁ := (ContinuousLinearMap.adjoint T, hilbertAntilinearAdjoint A))
      (y₂ := (T, A)) h1.symm rfl
    exact ⟨(Prod.ext_iff.mp huniq).1, (Prod.ext_iff.mp huniq).2⟩
  have hpol_A : ∀ x y : H,
      inner ℂ (x + y) (A (x + y)) - inner ℂ (x - y) (A (x - y)) = 4 * inner ℂ x (A y) := by
    intro x y
    have hyx : inner ℂ y (A x) = inner ℂ x (A y) := by
      rw [← inner_hilbertAntilinearAdjoint_right, hTA_adj.2]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [hyx]
    ring
  have hpol_T : ∀ x y : H,
      inner ℂ (x + y) (T (x + y)) - inner ℂ (x - y) (T (x - y)) =
        4 * ((inner ℂ x (T y)).re : ℂ) := by
    intro x y
    have hyx : inner ℂ y (T x) = star (inner ℂ x (T y)) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hTA_adj.1, ← inner_conj_symm]
      rfl
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [hyx, Complex.star_def]
    have hconj := Complex.add_conj (inner ℂ x (T y))
    push_cast at hconj ⊢
    linear_combination (2 : ℂ) * hconj
  have hpol_re : ∀ x y : H,
      4 * (inner ℂ x (Φ y)).re =
        (inner ℂ (x + y) (Φ (x + y))).re - (inner ℂ (x - y) (Φ (x - y))).re := by
    intro x y
    have hΦ_eq : Φ = T.restrictScalars ℝ + antilinearToReal A := hdecomp
    have hsum : inner ℂ (x + y) (Φ (x + y)) - inner ℂ (x - y) (Φ (x - y)) =
        4 * (((inner ℂ x (T y)).re : ℂ) + inner ℂ x (A y)) := by
      rw [hΦ_eq]
      simp only [add_apply, antilinearToReal_apply, inner_add_right]
      change (inner ℂ (x + y) (T (x + y)) + inner ℂ (x + y) (A (x + y))) -
          (inner ℂ (x - y) (T (x - y)) + inner ℂ (x - y) (A (x - y))) =
        4 * (((inner ℂ x (T y)).re : ℂ) + inner ℂ x (A y))
      calc (inner ℂ (x + y) (T (x + y)) + inner ℂ (x + y) (A (x + y))) -
              (inner ℂ (x - y) (T (x - y)) + inner ℂ (x - y) (A (x - y)))
          = (inner ℂ (x + y) (T (x + y)) - inner ℂ (x - y) (T (x - y))) +
              (inner ℂ (x + y) (A (x + y)) - inner ℂ (x - y) (A (x - y))) := by ring
        _ = 4 * ((inner ℂ x (T y)).re : ℂ) + 4 * inner ℂ x (A y) := by rw [hpol_T, hpol_A]
        _ = 4 * (((inner ℂ x (T y)).re : ℂ) + inner ℂ x (A y)) := by ring
    have hre := congrArg Complex.re hsum
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.add_re, Complex.ofReal_re] at hre
    have hinner_Φ : (inner ℂ x (Φ y)).re = (inner ℂ x (T y)).re + (inner ℂ x (A y)).re := by
      rw [hΦ_eq]
      simp [antilinearToReal_apply, inner_add_right]
    linarith
  have hunit_bound : ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 →
      |(inner ℂ x (Φ y)).re| ≤ hilbertNumericalRadius Φ := by
    intro x y hx hy
    have h1 : 4 * |(inner ℂ x (Φ y)).re| ≤
        hilbertNumericalRadius Φ * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by
      have habs : 4 * |(inner ℂ x (Φ y)).re| =
          |(inner ℂ (x + y) (Φ (x + y))).re - (inner ℂ (x - y) (Φ (x - y))).re| := by
        rw [← hpol_re x y, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [habs]
      calc |(inner ℂ (x + y) (Φ (x + y))).re - (inner ℂ (x - y) (Φ (x - y))).re|
          ≤ |(inner ℂ (x + y) (Φ (x + y))).re| + |(inner ℂ (x - y) (Φ (x - y))).re| :=
              abs_sub _ _
        _ ≤ ‖inner ℂ (x + y) (Φ (x + y))‖ + ‖inner ℂ (x - y) (Φ (x - y))‖ :=
              add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
        _ ≤ hilbertNumericalRadius Φ * ‖x + y‖ ^ 2 + hilbertNumericalRadius Φ * ‖x - y‖ ^ 2 :=
              add_le_add (norm_inner_apply_self_le_hilbertNumericalRadius Φ _)
                (norm_inner_apply_self_le_hilbertNumericalRadius Φ _)
        _ = hilbertNumericalRadius Φ * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by ring
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 := by
      have hp := parallelogram_law_with_norm ℂ x y
      rw [hx, hy] at hp
      linarith
    rw [hpar] at h1
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (hilbertNumericalRadius_nonneg Φ) fun y ↦ ?_
  by_cases hy : y = 0
  · simp [hy]
  by_cases hΦy : Φ y = 0
  · rw [hΦy, norm_zero]
    exact mul_nonneg (hilbertNumericalRadius_nonneg Φ) (norm_nonneg y)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hΦy_pos : 0 < ‖Φ y‖ := norm_pos_iff.mpr hΦy
  let u : H := (‖y‖⁻¹ : ℝ) • y
  let v : H := (‖Φ y‖⁻¹ : ℝ) • Φ y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΦy_pos.le), inv_mul_cancel₀ hΦy_pos.ne']
  have hinner_vu : (inner ℂ v (Φ u)).re = ‖Φ y‖ / ‖y‖ := by
    have hΦu : Φ u = (‖y‖⁻¹ : ℝ) • Φ y := Φ.map_smul _ _
    dsimp only [v]
    rw [hΦu, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    norm_cast
    field_simp [hy_pos.ne', hΦy_pos.ne']
  have hb := hunit_bound v u hv_norm hu_norm
  rw [hinner_vu, abs_of_pos (div_pos hΦy_pos hy_pos), div_le_iff₀ hy_pos] at hb
  exact hb

/-- **Corollary 6.7 (part 1)** (`main.tex:1207-1213`): for any continuous antilinear
operator `A : H →L⋆[ℂ] H`, `W(A) = W((A + A^*) / 2)`. -/
theorem hilbertNumericalRange_antilinear_eq_antilinearRealPart (A : H →L⋆[ℂ] H) :
    hilbertNumericalRange (antilinearToReal A) =
      hilbertNumericalRange (antilinearToReal (antilinearRealPart A)) := by
  ext z
  simp only [mem_hilbertNumericalRange_iff, antilinearToReal_apply]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [inner_self_antilinear_eq_antilinearRealPart]

/-- **Corollary 6.7 (part 2)** (`main.tex:1207-1213`): for any continuous antilinear
operator `A : H →L⋆[ℂ] H`, `w(A) = ‖A + A^*‖ / 2`. -/
theorem hilbertNumericalRadius_antilinear_eq (A : H →L⋆[ℂ] H) :
    hilbertNumericalRadius (antilinearToReal A) = ‖antilinearRealPart A‖ := by
  have h1 : hilbertNumericalRadius (antilinearToReal A) =
      hilbertNumericalRadius (antilinearToReal (antilinearRealPart A)) := by
    rw [hilbertNumericalRadius_def, hilbertNumericalRadius_def,
      hilbertNumericalRange_antilinear_eq_antilinearRealPart]
  have hself : hilbertRealAdjoint (antilinearToReal (antilinearRealPart A)) =
      antilinearToReal (antilinearRealPart A) := by
    rw [hilbertRealAdjoint_antilinearToReal, hilbertAntilinearAdjoint_antilinearRealPart]
  rw [h1, hilbertNumericalRadius_eq_opNorm_of_isSelfAdjoint hself, norm_antilinearToReal]

/-- The spectral radius `r(Φ) = sup {|λ| : λ ∈ σ(Φ)}` of a real-linear operator `Φ : H →L[ℝ] H`. -/
noncomputable def realSpectralRadius (Φ : H →L[ℝ] H) : ℝ :=
  sSup (norm '' realSpectrum Φ)

lemma realSpectralRadius_le_hilbertNumericalRadius (Φ : H →L[ℝ] H) :
    realSpectralRadius Φ ≤ hilbertNumericalRadius Φ := by
  by_cases hne : (realSpectrum Φ).Nonempty
  · refine csSup_le (hne.image norm) ?_
    rintro _ ⟨lam, hlam, rfl⟩
    have hmem : lam ∈ closure (hilbertNumericalRange Φ) := by
      rw [hilbertNumericalRange_eq_banachNumericalRange]
      exact realSpectrum_subset_closure_banachNumericalRange Φ hlam
    have hsub : closure (hilbertNumericalRange Φ) ⊆
        Metric.closedBall (0 : ℂ) (hilbertNumericalRadius Φ) := by
      refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, hilbertNumericalRadius_def]
      exact le_csSup (bddAbove_norm_image_hilbertNumericalRange Φ) ⟨z, hz, rfl⟩
    have hball := hsub hmem
    rwa [Metric.mem_closedBall, dist_zero_right] at hball
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [realSpectralRadius, hne, hilbertNumericalRadius_nonneg Φ]

/-- **Theorem 6.8 (part 1)** (`main.tex:1219-1225`): if `w(Φ) = ‖Φ‖`, then
`r(Φ) = w(Φ) = ‖Φ‖`. -/
theorem realSpectralRadius_eq_hilbertNumericalRadius_of_eq_opNorm {Φ : H →L[ℝ] H}
    (hw : hilbertNumericalRadius Φ = ‖Φ‖) :
    realSpectralRadius Φ = hilbertNumericalRadius Φ ∧ hilbertNumericalRadius Φ = ‖Φ‖ := by
  refine ⟨le_antisymm (realSpectralRadius_le_hilbertNumericalRadius Φ) ?_, hw⟩
  by_cases hΦ : Φ = 0
  · rw [hΦ]
    have hw0 : hilbertNumericalRadius (0 : H →L[ℝ] H) ≤ 0 := by
      simpa using hilbertNumericalRadius_le_opNorm (0 : H →L[ℝ] H)
    have hr0 : 0 ≤ realSpectralRadius (0 : H →L[ℝ] H) :=
      Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z)
    linarith
  have hΦ_pos : 0 < ‖Φ‖ := norm_pos_iff.mpr hΦ
  rw [hw]
  have h_exists_approx : ∀ n : ℕ, ∃ x : H, ‖x‖ = 1 ∧
      ‖Φ‖ - 1 / ((n : ℝ) + 1) < ‖inner ℂ x (Φ x)‖ := by
    intro n
    by_contra hno
    push Not at hno
    have hsup_le : hilbertNumericalRadius Φ ≤ ‖Φ‖ - 1 / ((n : ℝ) + 1) := by
      rw [hilbertNumericalRadius_def]
      by_cases hne : (hilbertNumericalRange Φ).Nonempty
      · refine csSup_le (hne.image norm) ?_
        rintro _ ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        exact hno x hx
      · have hx0 : ∃ x : H, x ≠ 0 := by
          by_contra h
          push Not at h
          apply hΦ
          ext y
          simp [h y]
        obtain ⟨x, hx⟩ := hx0
        exfalso
        apply hne
        refine ⟨inner ℂ ((‖x‖⁻¹ : ℝ) • x) (Φ ((‖x‖⁻¹ : ℝ) • x)), (‖x‖⁻¹ : ℝ) • x, ?_, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose xn hxn_norm hxn_gt using h_exists_approx
  let zn : ℕ → ℂ := fun n ↦ inner ℂ (xn n) (Φ (xn n))
  have hzn_bdd : ∀ n : ℕ, zn n ∈ Metric.closedBall (0 : ℂ) ‖Φ‖ := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖zn n‖ ≤ ‖xn n‖ * ‖Φ (xn n)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖Φ‖ * ‖xn n‖) := mul_le_mul (le_of_eq (hxn_norm n)) (Φ.le_opNorm _)
          (norm_nonneg _) zero_le_one
      _ = ‖Φ‖ := by rw [hxn_norm n]; ring
  obtain ⟨lam, _, ns, hns, hlam_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) ‖Φ‖).tendsto_subseq hzn_bdd
  have hlam_norm : ‖lam‖ = ‖Φ‖ := by
    refine le_antisymm ?_ ?_
    · have h1 : Tendsto (fun k ↦ ‖zn (ns k)‖) atTop (𝓝 ‖lam‖) := hlam_lim.norm
      exact le_of_tendsto' h1 fun k ↦ by
        have h := hzn_bdd (ns k)
        rwa [Metric.mem_closedBall, dist_zero_right] at h
    · have h1 : Tendsto (fun k ↦ ‖Φ‖ - 1 / ((ns k : ℝ) + 1)) atTop (𝓝 (‖Φ‖ - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hns.tendsto_atTop)
      rw [sub_zero] at h1
      exact le_of_tendsto_of_tendsto h1 hlam_lim.norm
        (Eventually.of_forall fun k ↦ (hxn_gt (ns k)).le)
  have hlam_spec : lam ∈ realSpectrum Φ := by
    rw [realSpectrum_eq_approx_union_surjective]
    left
    rw [mem_realApproxPointSpectrum_iff]
    rintro ⟨c, hc_pos, hc_bound⟩
    have hsq_tendsto : Tendsto (fun k ↦ ‖(Φ - lam • ContinuousLinearMap.id ℝ H) (xn (ns k))‖ ^ 2)
        atTop (𝓝 0) := by
      have hbound : ∀ k : ℕ, ‖(Φ - lam • ContinuousLinearMap.id ℝ H) (xn (ns k))‖ ^ 2 ≤
          2 * ‖Φ‖ ^ 2 - 2 * (star lam * zn (ns k)).re := by
        intro k
        have h1 : (inner ℂ ((Φ - lam • ContinuousLinearMap.id ℝ H) (xn (ns k)))
            ((Φ - lam • ContinuousLinearMap.id ℝ H) (xn (ns k)))).re =
            ‖(Φ - lam • ContinuousLinearMap.id ℝ H) (xn (ns k))‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
        have hΦx_le : ‖Φ (xn (ns k))‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
          have h := Φ.le_opNorm (xn (ns k))
          rw [hxn_norm (ns k), mul_one] at h
          nlinarith [norm_nonneg (Φ (xn (ns k)))]
        have hlamx : (inner ℂ (lam • xn (ns k)) (lam • xn (ns k))).re = ‖Φ‖ ^ 2 := by
          rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hxn_norm (ns k),
            RCLike.ofReal_one, one_pow, mul_one, Complex.conj_mul', hlam_norm]
          norm_cast
        have hcross : (inner ℂ (lam • xn (ns k)) (Φ (xn (ns k)))).re =
            (star lam * zn (ns k)).re := by
          rw [inner_smul_left]
          rfl
        have hcross2 : (inner ℂ (Φ (xn (ns k))) (lam • xn (ns k))).re =
            (star lam * zn (ns k)).re := by
          rw [← inner_conj_symm, Complex.conj_re, hcross]
        rw [← h1]
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          inner_sub_left, inner_sub_right, Complex.sub_re]
        have hΦ_norm_sq : (inner ℂ (Φ (xn (ns k))) (Φ (xn (ns k)))).re = ‖Φ (xn (ns k))‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
        linarith
      have hlim_rhs : Tendsto (fun k ↦ 2 * ‖Φ‖ ^ 2 - 2 * (star lam * zn (ns k)).re)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ 2 * ‖Φ‖ ^ 2 - 2 * (star lam * zn (ns k)).re)
            atTop (𝓝 (2 * ‖Φ‖ ^ 2 - 2 * (star lam * lam).re)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul
            (Complex.continuous_re.tendsto _ |>.comp (tendsto_const_nhds.mul hlam_lim)))
        have hstar : (star lam * lam).re = ‖Φ‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', hlam_norm]
          norm_cast
        rw [hstar] at h1
        simpa using h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
        (fun _ ↦ sq_nonneg _) hbound
    have habs : Tendsto (fun k ↦ |‖(Φ - lam • ContinuousLinearMap.id ℝ H) (xn (ns k))‖|)
        atTop (𝓝 0) := by
      have hsqrt := hsq_tendsto.sqrt
      simpa [Real.sqrt_sq_eq_abs] using hsqrt
    have hlim_zero : Tendsto (fun k ↦ ‖(Φ - lam • ContinuousLinearMap.id ℝ H) (xn (ns k))‖)
        atTop (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
    have hge : ∀ k : ℕ, c ≤ ‖(Φ - lam • ContinuousLinearMap.id ℝ H) (xn (ns k))‖ := by
      intro k
      have h := hc_bound (xn (ns k))
      rwa [hxn_norm (ns k), mul_one] at h
    have hcle : c ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero (Eventually.of_forall hge)
    linarith
  have hbdd_spec : BddAbove (norm '' realSpectrum Φ) := by
    refine ⟨‖Φ‖, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    have hball := realSpectrum_subset_closedBall Φ hμ
    rwa [Metric.mem_closedBall, dist_zero_right] at hball
  rw [← hlam_norm]
  exact le_csSup hbdd_spec ⟨lam, hlam_spec, rfl⟩

/-- **Theorem 6.8 (part 2)** (`main.tex:1219-1225`): if `Φ^* = Φ`, then
`r(Φ) = w(Φ) = ‖Φ‖`. -/
theorem realSpectralRadius_eq_hilbertNumericalRadius_of_isSelfAdjoint {Φ : H →L[ℝ] H}
    (hΦ : hilbertRealAdjoint Φ = Φ) :
    realSpectralRadius Φ = hilbertNumericalRadius Φ ∧ hilbertNumericalRadius Φ = ‖Φ‖ :=
  realSpectralRadius_eq_hilbertNumericalRadius_of_eq_opNorm
    (hilbertNumericalRadius_eq_opNorm_of_isSelfAdjoint hΦ)

private lemma circle_subset_realApproxPointSpectrum_antilinear_of_opNorm_eq
    [Nontrivial H] (B : H →L⋆[ℂ] H)
    (hr : realSpectralRadius (antilinearToReal B) = ‖B‖) :
    {z : ℂ | ‖z‖ = ‖B‖} ⊆ realApproxPointSpectrum (antilinearToReal B) := by
  by_cases hB : B = 0
  · intro z hz
    simp only [Set.mem_ofPred_eq, hB, norm_zero, norm_eq_zero] at hz
    subst hz
    rw [mem_realApproxPointSpectrum_iff]
    rintro ⟨c, hc_pos, hc_bound⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have h := hc_bound x
    simp [hB, antilinearToReal_apply] at h
    linarith [mul_pos hc_pos (norm_pos_iff.mpr hx)]
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have h_exists_lam : ∃ lam : ℂ, lam ∈ realSpectrum (antilinearToReal B) ∧ ‖lam‖ = ‖B‖ := by
    by_contra hno
    push Not at hno
    have hmax : ∀ z ∈ realSpectrum (antilinearToReal B), ‖z‖ < ‖B‖ := by
      intro z hz
      have hle : ‖z‖ ≤ ‖B‖ := by
        have hb := realSpectrum_subset_closedBall (antilinearToReal B) hz
        rw [Metric.mem_closedBall, dist_zero_right, norm_antilinearToReal] at hb
        exact hb
      exact lt_of_le_of_ne hle (hno z hz)
    have hcomp : IsCompact (realSpectrum (antilinearToReal B)) :=
      isCompact_realSpectrum (antilinearToReal B)
    have hne : (realSpectrum (antilinearToReal B)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [realSpectralRadius, hempty] at hr
      linarith
    obtain ⟨lam₀, hlam₀_mem, hlam₀_max⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
    have hsup_eq : realSpectralRadius (antilinearToReal B) = ‖lam₀‖ := by
      refine le_antisymm ?_ (le_csSup (by
        refine ⟨‖B‖, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact (hmax z hz).le) ⟨lam₀, hlam₀_mem, rfl⟩)
      refine csSup_le (hne.image norm) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hlam₀_max hz
    linarith [hmax lam₀ hlam₀_mem]
  obtain ⟨lam₀, hlam₀_spec, hlam₀_norm⟩ := h_exists_lam
  have hlam₀_nz : lam₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hlam₀_norm]; exact hB_pos.ne')
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz
  let u : ℂ := z / lam₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, hz, hlam₀_norm, div_self hB_pos.ne']
  let θ : ℝ := Complex.arg u
  have hu_exp : Complex.exp ((θ : ℂ) * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have hz_eq : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) ^ 2 * lam₀ = z := by
    rw [← Complex.exp_nat_mul]
    have harg : (2 : ℕ) * (((θ / 2 : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, hu_exp]
    exact div_mul_cancel₀ z hlam₀_nz
  have hz_spec : z ∈ realSpectrum (antilinearToReal B) := by
    rw [← hz_eq, sq, mul_assoc]
    exact exp_mul_mem_realSpectrum B (exp_mul_mem_realSpectrum B hlam₀_spec (θ / 2)) (θ / 2)
  have hz_frontier : z ∈ frontier (realSpectrum (antilinearToReal B)) := by
    refine ⟨subset_closure hz_spec, fun hint ↦ ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hint
    let w : ℂ := ((1 + δ / (2 * ‖B‖) : ℝ) : ℂ) * z
    have hw_dist : dist w z < δ := by
      rw [dist_eq_norm]
      have hsub : w - z = ((δ / (2 * ‖B‖) : ℝ) : ℂ) * z := by
        dsimp only [w]
        push_cast
        ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hz]
      have hdiv : δ / (2 * ‖B‖) * ‖B‖ = δ / 2 := by
        field_simp [hB_pos.ne']
      linarith
    have hw_spec : w ∈ realSpectrum (antilinearToReal B) := hδ_sub hw_dist
    have hw_ball := realSpectrum_subset_closedBall (antilinearToReal B) hw_spec
    rw [Metric.mem_closedBall, dist_zero_right, norm_antilinearToReal] at hw_ball
    have hw_norm : ‖w‖ = (1 + δ / (2 * ‖B‖)) * ‖B‖ := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hz]
    have hgt : ‖B‖ < (1 + δ / (2 * ‖B‖)) * ‖B‖ := by
      have hpos : 0 < δ / (2 * ‖B‖) * ‖B‖ := by positivity
      linarith
    linarith
  exact (frontier_realSpectrum_subset (antilinearToReal B) hz_frontier).1

/-- **Theorem 6.9** (`main.tex:1242-1250`): for a continuous antilinear operator `A : H →L⋆[ℂ] H`
on a nonzero complex Hilbert space `H` (`[Nontrivial H]`) and its self-adjoint part
`A₁ = (A + A^*) / 2`, the four conditions are equivalent:
(i) `w(A) = ‖A‖`;
(ii) `‖A‖ = ‖A₁‖`;
(iii) `{z ∈ ℂ | ‖z‖ = ‖A‖} ⊆ σ_{ap}(A)`;
(iv) `{z ∈ ℂ | ‖z‖ = ‖A‖} ⊆ σ_{ap}(A₁)`.
See `antilinear_numericalRadius_eq_opNorm_tfae_counterexample_zero_space` for why `[Nontrivial H]`
is necessary on `H = {0}`. -/
theorem antilinear_numericalRadius_eq_opNorm_tfae [Nontrivial H] (A : H →L⋆[ℂ] H) :
    List.TFAE
      [ hilbertNumericalRadius (antilinearToReal A) = ‖A‖,
        ‖A‖ = ‖antilinearRealPart A‖,
        {z : ℂ | ‖z‖ = ‖A‖} ⊆ realApproxPointSpectrum (antilinearToReal A),
        {z : ℂ | ‖z‖ = ‖A‖} ⊆
          realApproxPointSpectrum (antilinearToReal (antilinearRealPart A)) ] := by
  have h12 : hilbertNumericalRadius (antilinearToReal A) = ‖A‖ ↔ ‖A‖ = ‖antilinearRealPart A‖ := by
    rw [hilbertNumericalRadius_antilinear_eq A, eq_comm]
  have h13 : hilbertNumericalRadius (antilinearToReal A) = ‖A‖ →
      {z : ℂ | ‖z‖ = ‖A‖} ⊆ realApproxPointSpectrum (antilinearToReal A) := by
    intro hw
    rw [← norm_antilinearToReal A] at hw
    obtain ⟨hr, _⟩ := realSpectralRadius_eq_hilbertNumericalRadius_of_eq_opNorm hw
    rw [hw, norm_antilinearToReal] at hr
    exact circle_subset_realApproxPointSpectrum_antilinear_of_opNorm_eq A hr
  have h31 : {z : ℂ | ‖z‖ = ‖A‖} ⊆ realApproxPointSpectrum (antilinearToReal A) →
      hilbertNumericalRadius (antilinearToReal A) = ‖A‖ := by
    intro hsub
    refine le_antisymm ?_ ?_
    · rw [← norm_antilinearToReal A]
      exact hilbertNumericalRadius_le_opNorm (antilinearToReal A)
    · have hz_mem : (‖A‖ : ℂ) ∈ {z : ℂ | ‖z‖ = ‖A‖} := by
        simp
      have hz_spec : (‖A‖ : ℂ) ∈ realSpectrum (antilinearToReal A) :=
        realApproxPointSpectrum_subset_realSpectrum (antilinearToReal A) (hsub hz_mem)
      have hbdd : BddAbove (norm '' realSpectrum (antilinearToReal A)) := by
        refine ⟨‖A‖, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        have hb := realSpectrum_subset_closedBall (antilinearToReal A) hw
        rwa [Metric.mem_closedBall, dist_zero_right, norm_antilinearToReal] at hb
      have hle_r : ‖A‖ ≤ realSpectralRadius (antilinearToReal A) := by
        have hnorm : ‖((‖A‖ : ℝ) : ℂ)‖ = ‖A‖ := by simp
        rw [← hnorm]
        exact le_csSup hbdd ⟨(‖A‖ : ℂ), hz_spec, rfl⟩
      exact hle_r.trans (realSpectralRadius_le_hilbertNumericalRadius (antilinearToReal A))
  have h24 : ‖A‖ = ‖antilinearRealPart A‖ →
      {z : ℂ | ‖z‖ = ‖A‖} ⊆
        realApproxPointSpectrum (antilinearToReal (antilinearRealPart A)) := by
    intro heq
    rw [heq]
    have hself : hilbertRealAdjoint (antilinearToReal (antilinearRealPart A)) =
        antilinearToReal (antilinearRealPart A) := by
      rw [hilbertRealAdjoint_antilinearToReal, hilbertAntilinearAdjoint_antilinearRealPart]
    obtain ⟨hr, hr2⟩ := realSpectralRadius_eq_hilbertNumericalRadius_of_isSelfAdjoint hself
    rw [hr2, norm_antilinearToReal] at hr
    exact circle_subset_realApproxPointSpectrum_antilinear_of_opNorm_eq (antilinearRealPart A) hr
  have h42 : {z : ℂ | ‖z‖ = ‖A‖} ⊆
      realApproxPointSpectrum (antilinearToReal (antilinearRealPart A)) →
      ‖A‖ = ‖antilinearRealPart A‖ := by
    intro hsub
    have hle1 : ‖antilinearRealPart A‖ ≤ ‖A‖ := by
      rw [← hilbertNumericalRadius_antilinear_eq A, ← norm_antilinearToReal A]
      exact hilbertNumericalRadius_le_opNorm (antilinearToReal A)
    have hle2 : ‖A‖ ≤ ‖antilinearRealPart A‖ := by
      have hz_mem : (‖A‖ : ℂ) ∈ {z : ℂ | ‖z‖ = ‖A‖} := by
        simp
      have hz_spec : (‖A‖ : ℂ) ∈ realSpectrum (antilinearToReal (antilinearRealPart A)) :=
        realApproxPointSpectrum_subset_realSpectrum _ (hsub hz_mem)
      have hb := realSpectrum_subset_closedBall (antilinearToReal (antilinearRealPart A)) hz_spec
      rw [Metric.mem_closedBall, dist_zero_right, norm_antilinearToReal] at hb
      simpa using hb
    exact le_antisymm hle2 hle1
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 → 3 := h13
  tfae_have 3 → 1 := h31
  tfae_have 2 → 4 := h24
  tfae_have 4 → 2 := h42
  tfae_finish

/-- **Theorem 6.10** (`main.tex:1271-1274`): for a continuous antilinear operator `A : H →L⋆[ℂ] H`
on a complex Hilbert space `H` of dimension at least `2`, with self-adjoint part
`A₁ = (A + A^*) / 2`, `‖A₁‖ ∈ σ_p(A₁)` if and only if `W(A) = {z ∈ ℂ | ‖z‖ ≤ ‖A₁‖}`.
See `opNorm_mem_realPointSpectrum_iff_hilbertNumericalRange_eq_closedBall_counterexample_one_dim`
for why `2 ≤ Module.rank ℂ H` is necessary on 1-dimensional spaces. -/
theorem opNorm_mem_realPointSpectrum_iff_hilbertNumericalRange_eq_closedBall
    (hdim : 2 ≤ Module.rank ℂ H) (A : H →L⋆[ℂ] H) :
    (‖antilinearRealPart A‖ : ℂ) ∈ realPointSpectrum (antilinearToReal (antilinearRealPart A)) ↔
      hilbertNumericalRange (antilinearToReal A) =
        Metric.closedBall (0 : ℂ) ‖antilinearRealPart A‖ := by
  let A₁ := antilinearRealPart A
  constructor
  · intro hp
    rw [mem_realPointSpectrum_iff, injective_iff_map_eq_zero] at hp
    push Not at hp
    obtain ⟨x, hx_eig, hx_nz⟩ := hp
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, antilinearToReal_apply,
      sub_eq_zero] at hx_eig
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_nz
    let u : H := (‖x‖⁻¹ : ℝ) • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hu_eig : A₁ u = ((‖A₁‖ : ℝ) : ℂ) • u := by
      have h1 : A₁ ((‖x‖⁻¹ : ℝ) • x) = ((‖x‖⁻¹ : ℝ) : ℂ) • A₁ x := by
        rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal]
      dsimp only [u]
      rw [h1, hx_eig, ← Complex.coe_smul, smul_smul, mul_comm, ← smul_smul]
    have hinner_u : inner ℂ u (A₁ u) = ((‖A₁‖ : ℝ) : ℂ) := by
      rw [hu_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
      simp
    refine le_antisymm ?_ ?_
    · intro z hz
      rw [hilbertNumericalRange_antilinear_eq_antilinearRealPart A,
        mem_hilbertNumericalRange_iff] at hz
      obtain ⟨y, hy_norm, rfl⟩ := hz
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖inner ℂ y (antilinearToReal A₁ y)‖ ≤ ‖y‖ * ‖A₁ y‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖A₁‖ * ‖y‖) := mul_le_mul (le_of_eq hy_norm) (A₁.le_opNorm _)
            (norm_nonneg _) zero_le_one
        _ = ‖A₁‖ := by rw [hy_norm]; ring
    · rw [hilbertNumericalRange_antilinear_eq_antilinearRealPart A]
      have hball := closedBall_subset_hilbertNumericalRange_add hdim (0 : H →L[ℂ] H) A₁ hu_norm
      have hrad : ‖inner ℂ u (A₁ u)‖ = ‖A₁‖ := by
        rw [hinner_u, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      rw [hrad] at hball
      simpa using hball
  · intro heq
    have hmem : ((‖A₁‖ : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) ‖A₁‖ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp
    rw [← heq, hilbertNumericalRange_antilinear_eq_antilinearRealPart A,
      mem_hilbertNumericalRange_iff] at hmem
    obtain ⟨u, hu_norm, hu_inner⟩ := hmem
    rw [mem_realPointSpectrum_iff, injective_iff_map_eq_zero]
    push Not
    refine ⟨u, ?_, norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)⟩
    have hu_inner' : inner ℂ u (A₁ u) = ((‖A₁‖ : ℝ) : ℂ) := hu_inner
    have hsq_le : ‖A₁ u - ((‖A₁‖ : ℝ) : ℂ) • u‖ ^ 2 ≤ 0 := by
      have h1 : (inner ℂ (A₁ u - ((‖A₁‖ : ℝ) : ℂ) • u)
          (A₁ u - ((‖A₁‖ : ℝ) : ℂ) • u)).re =
          ‖A₁ u - ((‖A₁‖ : ℝ) : ℂ) • u‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      have hA₁u_le : ‖A₁ u‖ ^ 2 ≤ ‖A₁‖ ^ 2 := by
        have h := A₁.le_opNorm u
        rw [hu_norm, mul_one] at h
        nlinarith [norm_nonneg (A₁ u)]
      have hcross1 : (inner ℂ (((‖A₁‖ : ℝ) : ℂ) • u) (A₁ u)).re = ‖A₁‖ ^ 2 := by
        rw [inner_smul_left, Complex.conj_ofReal, hu_inner']
        norm_cast
        ring
      have hcross2 : (inner ℂ (A₁ u) (((‖A₁‖ : ℝ) : ℂ) • u)).re = ‖A₁‖ ^ 2 := by
        rw [← inner_conj_symm, Complex.conj_re, hcross1]
      have hself_A₁ : (inner ℂ (A₁ u) (A₁ u)).re = ‖A₁ u‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      have hself_u : (inner ℂ (((‖A₁‖ : ℝ) : ℂ) • u) (((‖A₁‖ : ℝ) : ℂ) • u)).re = ‖A₁‖ ^ 2 := by
        rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm,
          Complex.conj_ofReal]
        simp [sq]
      rw [← h1]
      simp only [inner_sub_left, inner_sub_right, Complex.sub_re]
      linarith
    have hnorm_zero : ‖A₁ u - ((‖A₁‖ : ℝ) : ℂ) • u‖ = 0 := by
      nlinarith [norm_nonneg (A₁ u - ((‖A₁‖ : ℝ) : ℂ) • u)]
    rw [norm_eq_zero, sub_eq_zero] at hnorm_zero
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, antilinearToReal_apply, sub_eq_zero]
    exact hnorm_zero

/-- **Theorem 6.11 (part 1)**: for `T : H →L[ℂ] H` and `A : H →L⋆[ℂ] H` with `A₁ = (A + A^*) / 2`,
`W(T + A) = W(T + A₁)`. -/
theorem hilbertNumericalRange_add_antilinearRealPart_eq (T : H →L[ℂ] H) (A : H →L⋆[ℂ] H) :
    hilbertNumericalRange (T.restrictScalars ℝ + antilinearToReal A) =
      hilbertNumericalRange (T.restrictScalars ℝ + antilinearToReal (antilinearRealPart A)) := by
  ext z
  simp only [mem_hilbertNumericalRange_iff, add_apply, antilinearToReal_apply, inner_add_right]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [inner_self_antilinear_eq_antilinearRealPart]

/-- **Theorem 6.11 (part 2)**: for `T : H →L[ℂ] H` and `A : H →L⋆[ℂ] H` with `A₁ = (A + A^*) / 2`,
`‖T + A₁‖ / 2 ≤ ‖T + 2 A₁‖ / 2 ≤ w(T + A₁) = w(T + A) ≤ ‖T + A₁‖`. -/
theorem half_opNorm_add_two_smul_le_hilbertNumericalRadius (T : H →L[ℂ] H) (A : H →L⋆[ℂ] H) :
    (1 / 2 : ℝ) * ‖T.restrictScalars ℝ + antilinearToReal (antilinearRealPart A)‖ ≤
      (1 / 2 : ℝ) *
        ‖T.restrictScalars ℝ + ((2 : ℝ) : ℂ) • antilinearToReal (antilinearRealPart A)‖ ∧
    (1 / 2 : ℝ) *
        ‖T.restrictScalars ℝ + ((2 : ℝ) : ℂ) • antilinearToReal (antilinearRealPart A)‖ ≤
      hilbertNumericalRadius (T.restrictScalars ℝ + antilinearToReal (antilinearRealPart A)) ∧
    hilbertNumericalRadius (T.restrictScalars ℝ + antilinearToReal (antilinearRealPart A)) =
      hilbertNumericalRadius (T.restrictScalars ℝ + antilinearToReal A) ∧
    hilbertNumericalRadius (T.restrictScalars ℝ + antilinearToReal A) ≤
      ‖T.restrictScalars ℝ + antilinearToReal (antilinearRealPart A)‖ := by
  let A₁ := antilinearRealPart A
  let Φ₁ : H →L[ℝ] H := T.restrictScalars ℝ + antilinearToReal A₁
  let Φ₂ : H →L[ℝ] H := T.restrictScalars ℝ + ((2 : ℝ) : ℂ) • antilinearToReal A₁
  have hw_eq : hilbertNumericalRadius Φ₁ =
      hilbertNumericalRadius (T.restrictScalars ℝ + antilinearToReal A) := by
    rw [hilbertNumericalRadius_def, hilbertNumericalRadius_def,
      hilbertNumericalRange_add_antilinearRealPart_eq T A]
  have h1 : (1 / 2 : ℝ) * ‖Φ₁‖ ≤ (1 / 2 : ℝ) * ‖Φ₂‖ := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hsplit : Φ₁ x = ((3 / 4 : ℝ) : ℂ) • Φ₂ x -
        ((1 / 4 : ℝ) : ℂ) • (Complex.I • Φ₂ (Complex.I • x)) := by
      have hTI : T (Complex.I • x) = Complex.I • T x := T.map_smul Complex.I x
      have hAI : A₁ (Complex.I • x) = -Complex.I • A₁ x := by
        rw [map_smulₛₗ, Complex.conj_I, neg_smul]
      change T x + A₁ x = ((3 / 4 : ℝ) : ℂ) • (T x + ((2 : ℝ) : ℂ) • A₁ x) -
        ((1 / 4 : ℝ) : ℂ) • (Complex.I • (T (Complex.I • x) + ((2 : ℝ) : ℂ) • A₁ (Complex.I • x)))
      rw [hTI, hAI]
      have hcollect : ((3 / 4 : ℝ) : ℂ) • (T x + ((2 : ℝ) : ℂ) • A₁ x) -
          ((1 / 4 : ℝ) : ℂ) •
            (Complex.I • (Complex.I • T x + ((2 : ℝ) : ℂ) • (-Complex.I • A₁ x))) =
          (((3 / 4 : ℝ) : ℂ) - ((1 / 4 : ℝ) : ℂ) * (Complex.I * Complex.I)) • T x +
          (((3 / 4 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) +
            ((1 / 4 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) * (Complex.I * Complex.I)) • A₁ x := by
        module
      rw [hcollect, Complex.I_mul_I]
      norm_num
    calc ‖Φ₁ x‖ = ‖((3 / 4 : ℝ) : ℂ) • Φ₂ x -
            ((1 / 4 : ℝ) : ℂ) • (Complex.I • Φ₂ (Complex.I • x))‖ := by rw [hsplit]
      _ ≤ ‖((3 / 4 : ℝ) : ℂ) • Φ₂ x‖ +
            ‖((1 / 4 : ℝ) : ℂ) • (Complex.I • Φ₂ (Complex.I • x))‖ := norm_sub_le _ _
      _ ≤ (3 / 4 : ℝ) * (‖Φ₂‖ * ‖x‖) + (1 / 4 : ℝ) * (‖Φ₂‖ * ‖x‖) := by
          rw [norm_smul, norm_smul, norm_smul, Complex.norm_I, one_mul,
            Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
          have hleI : ‖Φ₂ (Complex.I • x)‖ ≤ ‖Φ₂‖ * ‖x‖ := by
            simpa [norm_smul, Complex.norm_I] using Φ₂.le_opNorm (Complex.I • x)
          exact add_le_add
            (mul_le_mul_of_nonneg_left (Φ₂.le_opNorm x) (by positivity))
            (mul_le_mul_of_nonneg_left hleI (by positivity))
      _ = ‖Φ₂‖ * ‖x‖ := by ring
  have h2 : (1 / 2 : ℝ) * ‖Φ₂‖ ≤ hilbertNumericalRadius Φ₁ := by
    rw [mul_comm, ← div_eq_mul_one_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (hilbertNumericalRadius_nonneg Φ₁) (by norm_num)) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    by_cases hΦ₂x : Φ₂ x = 0
    · rw [hΦ₂x, norm_zero]
      exact mul_nonneg (mul_nonneg (hilbertNumericalRadius_nonneg Φ₁) (by norm_num)) (norm_nonneg x)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hΦ₂x_pos : 0 < ‖Φ₂ x‖ := norm_pos_iff.mpr hΦ₂x
    let u : H := (‖x‖⁻¹ : ℝ) • x
    let y : H := (‖Φ₂ x‖⁻¹ : ℝ) • Φ₂ x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΦ₂x_pos.le),
        inv_mul_cancel₀ hΦ₂x_pos.ne']
    have hpol_T : (1 / 4 : ℂ) * (inner ℂ (u + y) (T (u + y)) - inner ℂ (u - y) (T (u - y)) +
        Complex.I * inner ℂ (u + Complex.I • y) (T (u + Complex.I • y)) -
        Complex.I * inner ℂ (u - Complex.I • y) (T (u - Complex.I • y))) = inner ℂ y (T u) := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      linear_combination (1 / 2 : ℂ) * (inner ℂ u (T y) - inner ℂ y (T u)) * Complex.I_sq
    have hpol_A₁ : (1 / 4 : ℂ) * (inner ℂ (u + y) (A₁ (u + y)) - inner ℂ (u - y) (A₁ (u - y)) +
        Complex.I * inner ℂ (u + Complex.I • y) (A₁ (u + Complex.I • y)) -
        Complex.I * inner ℂ (u - Complex.I • y) (A₁ (u - Complex.I • y))) =
        2 * inner ℂ y (A₁ u) := by
      have hyu : inner ℂ u (A₁ y) = inner ℂ y (A₁ u) := by
        rw [← inner_hilbertAntilinearAdjoint_right, hilbertAntilinearAdjoint_antilinearRealPart]
      have hAI : A₁ (Complex.I • y) = -Complex.I • A₁ y := by
        rw [map_smulₛₗ, Complex.conj_I, neg_smul]
      simp only [map_add, map_sub, hAI, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      rw [hyu]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hpol_sum : inner ℂ y (Φ₂ u) =
        (1 / 4 : ℂ) * (inner ℂ (u + y) (Φ₁ (u + y)) - inner ℂ (u - y) (Φ₁ (u - y)) +
          Complex.I * inner ℂ (u + Complex.I • y) (Φ₁ (u + Complex.I • y)) -
          Complex.I * inner ℂ (u - Complex.I • y) (Φ₁ (u - Complex.I • y))) := by
      have hΦ₂_eq : inner ℂ y (Φ₂ u) = inner ℂ y (T u) + 2 * inner ℂ y (A₁ u) := by
        simp [Φ₂, antilinearToReal_apply, inner_add_right, inner_smul_right]
      rw [hΦ₂_eq, ← hpol_T, ← hpol_A₁]
      simp only [Φ₁, add_apply, antilinearToReal_apply, inner_add_right]
      change (1 / 4 : ℂ) * (inner ℂ (u + y) (T (u + y)) - inner ℂ (u - y) (T (u - y)) +
          Complex.I * inner ℂ (u + Complex.I • y) (T (u + Complex.I • y)) -
          Complex.I * inner ℂ (u - Complex.I • y) (T (u - Complex.I • y))) +
        (1 / 4 : ℂ) * (inner ℂ (u + y) (A₁ (u + y)) - inner ℂ (u - y) (A₁ (u - y)) +
          Complex.I * inner ℂ (u + Complex.I • y) (A₁ (u + Complex.I • y)) -
          Complex.I * inner ℂ (u - Complex.I • y) (A₁ (u - Complex.I • y))) =
        (1 / 4 : ℂ) * ((inner ℂ (u + y) (T (u + y)) + inner ℂ (u + y) (A₁ (u + y))) -
          (inner ℂ (u - y) (T (u - y)) + inner ℂ (u - y) (A₁ (u - y))) +
          Complex.I * (inner ℂ (u + Complex.I • y) (T (u + Complex.I • y)) +
            inner ℂ (u + Complex.I • y) (A₁ (u + Complex.I • y))) -
          Complex.I * (inner ℂ (u - Complex.I • y) (T (u - Complex.I • y)) +
            inner ℂ (u - Complex.I • y) (A₁ (u - Complex.I • y))))
      ring
    have hbound : ‖inner ℂ y (Φ₂ u)‖ ≤ 2 * hilbertNumericalRadius Φ₁ := by
      rw [hpol_sum, norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
      have htri : ‖inner ℂ (u + y) (Φ₁ (u + y)) - inner ℂ (u - y) (Φ₁ (u - y)) +
            Complex.I * inner ℂ (u + Complex.I • y) (Φ₁ (u + Complex.I • y)) -
            Complex.I * inner ℂ (u - Complex.I • y) (Φ₁ (u - Complex.I • y))‖ ≤
          hilbertNumericalRadius Φ₁ *
            (‖u + y‖ ^ 2 + ‖u - y‖ ^ 2 + ‖u + Complex.I • y‖ ^ 2 + ‖u - Complex.I • y‖ ^ 2) := by
        calc ‖inner ℂ (u + y) (Φ₁ (u + y)) - inner ℂ (u - y) (Φ₁ (u - y)) +
                Complex.I * inner ℂ (u + Complex.I • y) (Φ₁ (u + Complex.I • y)) -
                Complex.I * inner ℂ (u - Complex.I • y) (Φ₁ (u - Complex.I • y))‖
            ≤ ‖inner ℂ (u + y) (Φ₁ (u + y))‖ + ‖inner ℂ (u - y) (Φ₁ (u - y))‖ +
                ‖Complex.I * inner ℂ (u + Complex.I • y) (Φ₁ (u + Complex.I • y))‖ +
                ‖Complex.I * inner ℂ (u - Complex.I • y) (Φ₁ (u - Complex.I • y))‖ := by
              have t1 := norm_sub_le
                (inner ℂ (u + y) (Φ₁ (u + y)) - inner ℂ (u - y) (Φ₁ (u - y)) +
                  Complex.I * inner ℂ (u + Complex.I • y) (Φ₁ (u + Complex.I • y)))
                (Complex.I * inner ℂ (u - Complex.I • y) (Φ₁ (u - Complex.I • y)))
              have t2 := norm_add_le
                (inner ℂ (u + y) (Φ₁ (u + y)) - inner ℂ (u - y) (Φ₁ (u - y)))
                (Complex.I * inner ℂ (u + Complex.I • y) (Φ₁ (u + Complex.I • y)))
              have t3 := norm_sub_le
                (inner ℂ (u + y) (Φ₁ (u + y))) (inner ℂ (u - y) (Φ₁ (u - y)))
              linarith
          _ = ‖inner ℂ (u + y) (Φ₁ (u + y))‖ + ‖inner ℂ (u - y) (Φ₁ (u - y))‖ +
                ‖inner ℂ (u + Complex.I • y) (Φ₁ (u + Complex.I • y))‖ +
                ‖inner ℂ (u - Complex.I • y) (Φ₁ (u - Complex.I • y))‖ := by
              simp [Complex.norm_I]
          _ ≤ hilbertNumericalRadius Φ₁ * ‖u + y‖ ^ 2 +
                hilbertNumericalRadius Φ₁ * ‖u - y‖ ^ 2 +
                hilbertNumericalRadius Φ₁ * ‖u + Complex.I • y‖ ^ 2 +
                hilbertNumericalRadius Φ₁ * ‖u - Complex.I • y‖ ^ 2 := by
              gcongr <;> exact norm_inner_apply_self_le_hilbertNumericalRadius Φ₁ _
          _ = hilbertNumericalRadius Φ₁ *
                (‖u + y‖ ^ 2 + ‖u - y‖ ^ 2 +
                  ‖u + Complex.I • y‖ ^ 2 + ‖u - Complex.I • y‖ ^ 2) := by
              ring
      have hpar1 : ‖u + y‖ ^ 2 + ‖u - y‖ ^ 2 = 4 := by
        have hp := parallelogram_law_with_norm ℂ u y
        rw [hu_norm, hy_norm] at hp
        linarith
      have hpar2 : ‖u + Complex.I • y‖ ^ 2 + ‖u - Complex.I • y‖ ^ 2 = 4 := by
        have hp := parallelogram_law_with_norm ℂ u (Complex.I • y)
        rw [hu_norm, norm_smul, Complex.norm_I, one_mul, hy_norm] at hp
        linarith
      have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 1 / 4)
      rw [hpar1, add_assoc, hpar2] at hmul
      linarith
    have hinner_yu : ‖inner ℂ y (Φ₂ u)‖ = ‖Φ₂ x‖ / ‖x‖ := by
      have hΦ₂u : Φ₂ u = (‖x‖⁻¹ : ℝ) • Φ₂ x := Φ₂.map_smul _ _
      dsimp only [y]
      rw [hΦ₂u, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      push_cast
      rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hΦ₂x_pos.le, Real.norm_of_nonneg hx_pos.le]
      field_simp [hx_pos.ne', hΦ₂x_pos.ne']
    rw [hinner_yu, div_le_iff₀ hx_pos] at hbound
    linarith
  exact ⟨h1, h2, hw_eq, hw_eq ▸ hilbertNumericalRadius_le_opNorm Φ₁⟩

/-- **Proposition 6.12**: for any continuous real-linear operator `Φ : H →L[ℝ] H`,
`W(Φ^*) = {star z : z ∈ W(Φ)}`. -/
theorem hilbertNumericalRange_hilbertRealAdjoint (Φ : H →L[ℝ] H) :
    hilbertNumericalRange (hilbertRealAdjoint Φ) =
      star '' hilbertNumericalRange Φ := by
  have hsub : ∀ Ψ : H →L[ℝ] H,
      hilbertNumericalRange (hilbertRealAdjoint Ψ) ⊆ star '' hilbertNumericalRange Ψ := by
    intro Ψ z hz
    rw [mem_hilbertNumericalRange_iff] at hz
    obtain ⟨x, hx_norm, rfl⟩ := hz
    have hdecomp := eq_complexLinearPart_add_complexAntilinearPart Ψ
    set T : H →L[ℂ] H := Ψ.complexLinearPart
    set A : H →L⋆[ℂ] H := Ψ.complexAntilinearPart
    have hadj_eq : hilbertRealAdjoint Ψ =
        (ContinuousLinearMap.adjoint T).restrictScalars ℝ +
          antilinearToReal (hilbertAntilinearAdjoint A) := by
      rw [hdecomp, hilbertRealAdjoint_linear_add_antilinear]
    have hinner_adj : inner ℂ x (hilbertRealAdjoint Ψ x) =
        star (inner ℂ x (T x) + star (inner ℂ x (A x))) := by
      rw [hadj_eq]
      simp only [add_apply, antilinearToReal_apply, inner_add_right]
      have hT : inner ℂ x (ContinuousLinearMap.adjoint T x) = star (inner ℂ x (T x)) := by
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
        rfl
      change inner ℂ x (ContinuousLinearMap.adjoint T x) +
          inner ℂ x (hilbertAntilinearAdjoint A x) = _
      rw [hT, inner_hilbertAntilinearAdjoint_right, star_add, star_star]
    let c : ℂ := inner ℂ x (A x)
    have hexists_u : ∃ u : ℂ, ‖u‖ = 1 ∧ (star u) ^ 2 * c = star c := by
      by_cases hc : c = 0
      · refine ⟨1, by simp, ?_⟩
        simp [hc]
      · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        let θ : ℝ := Complex.arg c
        have hc_eq : ((‖c‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = c :=
          Complex.norm_mul_exp_arg_mul_I c
        refine ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ, ?_⟩
        have hstar_exp : star (Complex.exp ((θ : ℂ) * Complex.I)) =
            Complex.exp (-((θ : ℂ) * Complex.I)) := by
          rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
            Complex.conj_I]
          congr 1
          ring
        rw [hstar_exp, ← Complex.exp_nat_mul]
        calc Complex.exp ((2 : ℕ) * -((θ : ℂ) * Complex.I)) * c
            = Complex.exp ((2 : ℕ) * -((θ : ℂ) * Complex.I)) *
                (((‖c‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by rw [hc_eq]
          _ = ((‖c‖ : ℝ) : ℂ) *
                (Complex.exp ((2 : ℕ) * -((θ : ℂ) * Complex.I)) *
                  Complex.exp ((θ : ℂ) * Complex.I)) := by ring
          _ = ((‖c‖ : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
          _ = star (((‖c‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
              rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
                hstar_exp, mul_comm]
          _ = star c := by rw [hc_eq]
    obtain ⟨u, hu_norm, hu_rot⟩ := hexists_u
    let y : H := u • x
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, hu_norm, hx_norm, mul_one]
    have hinner_y : inner ℂ y (Ψ y) = inner ℂ x (T x) + star (inner ℂ x (A x)) := by
      rw [hdecomp]
      simp only [add_apply, antilinearToReal_apply, inner_add_right, y, map_smulₛₗ,
        inner_smul_left, inner_smul_right]
      have hu1 : star u * u = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hu_norm]
        norm_num
      have hu2 : star u * star u = (star u) ^ 2 := (sq (star u)).symm
      change star u * inner ℂ x (T (u • x)) + star u * (star u * inner ℂ x (A x)) =
        inner ℂ x (T x) + star (inner ℂ x (A x))
      rw [T.map_smul, inner_smul_right, ← mul_assoc, hu1, one_mul, ← mul_assoc, hu2, hu_rot]
    refine ⟨inner ℂ y (Ψ y), ⟨y, hy_norm, rfl⟩, ?_⟩
    rw [hinner_y, hinner_adj]
  refine le_antisymm (hsub Φ) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ hilbertNumericalRange (hilbertRealAdjoint (hilbertRealAdjoint Φ)) := by
    rwa [hilbertRealAdjoint_hilbertRealAdjoint]
  obtain ⟨w, hw, hstar_w⟩ := hsub (hilbertRealAdjoint Φ) hz'
  rw [← hstar_w, star_star]
  exact hw

end HilbertRadiusTheorems

/-! ### Remark 6.5: Circlet operators on `ℂ` -/

section Circlet

/-- **Remark 6.5**: the circlet operator `Φ_{α,β} : ℂ →L[ℝ] ℂ` defined by
`Φ_{α,β}(z) = α * z + β * star z`. -/
noncomputable def circletOperator (α β : ℂ) : ℂ →L[ℝ] ℂ :=
  (α • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ +
    antilinearToReal
      (β • ({ toLinearMap := (starRingEnd ℂ).toSemilinearMap
              cont := continuous_star } : ℂ →L⋆[ℂ] ℂ))

lemma circletOperator_apply (α β z : ℂ) :
    circletOperator α β z = α * z + β * star z := by
  change α * z + β * starRingEnd ℂ z = α * z + β * star z
  rfl

/-- **Remark 6.5**: the numerical range of the circlet operator `Φ_{α,β}` on `ℂ` is the circle
`{z ∈ ℂ | ‖z - α‖ = ‖β‖}`. -/
theorem hilbertNumericalRange_circletOperator (α β : ℂ) :
    hilbertNumericalRange (circletOperator α β) = Metric.sphere α ‖β‖ := by
  ext z
  simp only [mem_hilbertNumericalRange_iff, Metric.mem_sphere, dist_eq_norm,
    circletOperator_apply, RCLike.inner_apply, mul_comm _ (starRingEnd ℂ _)]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxx : star x * x = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hx]
      norm_num
    have heq : star x * (α * x + β * star x) - α = β * (star x) ^ 2 := by
      calc star x * (α * x + β * star x) - α
          = (star x * x) * α + β * (star x) ^ 2 - α := by ring
        _ = β * (star x) ^ 2 := by rw [hxx, one_mul]; ring
    change ‖star x * (α * x + β * star x) - α‖ = ‖β‖
    rw [heq, norm_mul, norm_pow, norm_star, hx, one_pow, mul_one]
  · intro hz
    by_cases hβ : β = 0
    · rw [hβ, norm_zero, norm_eq_zero, sub_eq_zero] at hz
      subst hz
      refine ⟨1, norm_one, ?_⟩
      simp [hβ]
    · let w : ℂ := (z - α) / β
      have hw : ‖w‖ = 1 := by
        rw [norm_div, hz, div_self (norm_ne_zero_iff.mpr hβ)]
      let θ : ℝ := Complex.arg w
      have hw_exp : Complex.exp ((θ : ℂ) * Complex.I) = w := by
        have h := Complex.norm_mul_exp_arg_mul_I w
        rw [hw, Complex.ofReal_one, one_mul] at h
        exact h
      let x : ℂ := Complex.exp (((-θ / 2 : ℝ) : ℂ) * Complex.I)
      have hx : ‖x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      refine ⟨x, hx, ?_⟩
      have hconj_x : star x = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [x]
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      have hxx : star x * x = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hx]
        norm_num
      have hsq : (star x) ^ 2 = w := by
        rw [hconj_x, ← Complex.exp_nat_mul, ← hw_exp]
        congr 1; push_cast; ring
      change star x * (α * x + β * star x) = z
      calc star x * (α * x + β * star x)
          = (star x * x) * α + β * (star x) ^ 2 := by ring
        _ = α + β * w := by rw [hxx, one_mul, hsq]
        _ = z := by
            dsimp only [w]
            rw [mul_div_cancel₀ _ hβ]
            ring

/-- **Remark 6.5**: the numerical range of the circlet operator `Φ_{α,β}` on `ℂ` is convex if
and only if its antilinear part vanishes (`β = 0`). -/
theorem convex_hilbertNumericalRange_circletOperator_iff (α β : ℂ) :
    Convex ℝ (hilbertNumericalRange (circletOperator α β)) ↔ β = 0 := by
  rw [hilbertNumericalRange_circletOperator]
  constructor
  · intro hconv
    by_contra hβ
    have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
    have h1 : α + (‖β‖ : ℂ) ∈ Metric.sphere α ‖β‖ := by
      simp
    have h2 : α - (‖β‖ : ℂ) ∈ Metric.sphere α ‖β‖ := by
      simp
    have hmid : (1 / 2 : ℝ) • (α + (‖β‖ : ℂ)) + (1 / 2 : ℝ) • (α - (‖β‖ : ℂ)) ∈
        Metric.sphere α ‖β‖ :=
      hconv h1 h2 (by norm_num) (by norm_num) (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) • (α + (‖β‖ : ℂ)) + (1 / 2 : ℝ) • (α - (‖β‖ : ℂ)) = α := by
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [hmid_eq, Metric.mem_sphere, dist_self] at hmid
    linarith
  · rintro rfl
    have heq : Metric.sphere α ‖(0 : ℂ)‖ = {α} := by
      ext z; simp
    rw [heq]
    exact convex_singleton α

end Circlet

/-! ### Dimension-guard counterexamples for Theorems 6.9 and 6.10 -/

section Counterexamples

/-- Counterexample showing that **Theorem 6.9** (`main.tex:1242-1250`) fails on the zero
Hilbert space `H₀ = EuclideanSpace ℂ (Fin 0)` without `[Nontrivial H]`: for `A = 0`,
`w(A) = ‖A‖ = 0` and `‖A‖ = ‖A₁‖ = 0`, whereas `σ_{ap}(A) = σ_{ap}(A₁) = ∅` does not contain
`{z ∈ ℂ | ‖z‖ = ‖A‖} = {0}`. -/
theorem antilinear_numericalRadius_eq_opNorm_tfae_counterexample_zero_space :
    let H₀ := EuclideanSpace ℂ (Fin 0)
    let A : H₀ →L⋆[ℂ] H₀ := 0
    hilbertNumericalRadius (antilinearToReal A) = ‖A‖ ∧
      ‖A‖ = ‖antilinearRealPart A‖ ∧
      ¬ ({z : ℂ | ‖z‖ = ‖A‖} ⊆ realApproxPointSpectrum (antilinearToReal A)) ∧
      ¬ ({z : ℂ | ‖z‖ = ‖A‖} ⊆
          realApproxPointSpectrum (antilinearToReal (antilinearRealPart A))) ∧
      ¬ List.TFAE
        [ hilbertNumericalRadius (antilinearToReal A) = ‖A‖,
          ‖A‖ = ‖antilinearRealPart A‖,
          {z : ℂ | ‖z‖ = ‖A‖} ⊆ realApproxPointSpectrum (antilinearToReal A),
          {z : ℂ | ‖z‖ = ‖A‖} ⊆
            realApproxPointSpectrum (antilinearToReal (antilinearRealPart A)) ] := by
  intro H₀ A
  have hA0 : A = 0 := rfl
  have hA1 : antilinearRealPart A = 0 := by simp [antilinearRealPart, hA0]
  have hw : hilbertNumericalRadius (antilinearToReal A) = ‖A‖ := by
    rw [hilbertNumericalRadius_antilinear_eq, hA1, hA0]
  have hnorm : ‖A‖ = ‖antilinearRealPart A‖ := by
    rw [hA1, hA0]
  have hnot3 : ¬ ({z : ℂ | ‖z‖ = ‖A‖} ⊆ realApproxPointSpectrum (antilinearToReal A)) := by
    intro hsub
    have h0mem : (0 : ℂ) ∈ {z : ℂ | ‖z‖ = ‖A‖} := by simp [hA0]
    have h0spec := hsub h0mem
    rw [mem_realApproxPointSpectrum_iff] at h0spec
    apply h0spec
    refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  have hnot4 : ¬ ({z : ℂ | ‖z‖ = ‖A‖} ⊆
      realApproxPointSpectrum (antilinearToReal (antilinearRealPart A))) := by
    rwa [hA1, ← hA0]
  have hnot_tfae : ¬ List.TFAE
      [ hilbertNumericalRadius (antilinearToReal A) = ‖A‖,
        ‖A‖ = ‖antilinearRealPart A‖,
        {z : ℂ | ‖z‖ = ‖A‖} ⊆ realApproxPointSpectrum (antilinearToReal A),
        {z : ℂ | ‖z‖ = ‖A‖} ⊆
          realApproxPointSpectrum (antilinearToReal (antilinearRealPart A)) ] := by
    intro htfae
    have h13 : (hilbertNumericalRadius (antilinearToReal A) = ‖A‖) ↔
        ({z : ℂ | ‖z‖ = ‖A‖} ⊆ realApproxPointSpectrum (antilinearToReal A)) :=
      htfae (hilbertNumericalRadius (antilinearToReal A) = ‖A‖) (by simp)
        ({z : ℂ | ‖z‖ = ‖A‖} ⊆ realApproxPointSpectrum (antilinearToReal A)) (by simp)
    exact hnot3 (h13.mp hw)
  exact ⟨hw, hnorm, hnot3, hnot4, hnot_tfae⟩

/-- Counterexample showing that **Theorem 6.10** (`main.tex:1271-1274`) fails on the
one-dimensional complex Hilbert space `H = ℂ` without `2 ≤ Module.rank ℂ H`: for the conjugation
operator `A(z) = conj z`, `A₁ = A`, `‖A₁‖ = 1 ∈ σ_p(A₁)`, whereas
`W(A) = {z ∈ ℂ | ‖z‖ = 1} ≠ {z ∈ ℂ | ‖z‖ ≤ 1}`. -/
theorem opNorm_mem_realPointSpectrum_iff_hilbertNumericalRange_eq_closedBall_counterexample_one_dim
    :
    let A : ℂ →L⋆[ℂ] ℂ :=
      { toLinearMap := (starRingEnd ℂ).toSemilinearMap
        cont := continuous_star }
    (‖antilinearRealPart A‖ : ℂ) ∈
        realPointSpectrum (antilinearToReal (antilinearRealPart A)) ∧
      hilbertNumericalRange (antilinearToReal A) ≠
        Metric.closedBall (0 : ℂ) ‖antilinearRealPart A‖ ∧
      ¬ ((‖antilinearRealPart A‖ : ℂ) ∈
          realPointSpectrum (antilinearToReal (antilinearRealPart A)) ↔
        hilbertNumericalRange (antilinearToReal A) =
          Metric.closedBall (0 : ℂ) ‖antilinearRealPart A‖) := by
  intro A
  have hA_apply : ∀ z : ℂ, A z = star z := fun _ ↦ rfl
  have hadj : hilbertAntilinearAdjoint A = A := by
    ext y
    refine ext_inner_left ℂ fun x ↦ ?_
    rw [inner_hilbertAntilinearAdjoint_right]
    simp only [RCLike.inner_apply, hA_apply, starRingEnd_apply]
    ring
  have hA1 : antilinearRealPart A = A := by
    ext x
    simp only [antilinearRealPart, hadj, smul_apply, add_apply, Complex.coe_smul]
    change (1 / 2 : ℝ) • (A x + A x) = A x
    rw [← two_smul ℝ (A x), smul_smul]
    norm_num
  have hnormA : ‖A‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      rw [hA_apply, norm_star, one_mul]
    · have h1 := A.le_opNorm (1 : ℂ)
      rw [hA_apply, star_one, norm_one, mul_one] at h1
      exact h1
  have hnormA1 : ‖antilinearRealPart A‖ = 1 := by rw [hA1, hnormA]
  have hp : (‖antilinearRealPart A‖ : ℂ) ∈
      realPointSpectrum (antilinearToReal (antilinearRealPart A)) := by
    rw [hnormA1, hA1, mem_realPointSpectrum_iff, injective_iff_map_eq_zero]
    push Not
    refine ⟨1, ?_, one_ne_zero⟩
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, antilinearToReal_apply,
      hA_apply, star_one, Complex.ofReal_one, one_smul, sub_self]
  have hW_eq : hilbertNumericalRange (antilinearToReal A) = Metric.sphere (0 : ℂ) 1 := by
    have hcirc : antilinearToReal A = circletOperator 0 1 := by
      ext z
      rw [antilinearToReal_apply, circletOperator_apply, hA_apply]
      ring
    rw [hcirc, hilbertNumericalRange_circletOperator]
    simp
  have hW_ne : hilbertNumericalRange (antilinearToReal A) ≠
      Metric.closedBall (0 : ℂ) ‖antilinearRealPart A‖ := by
    intro heq
    have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ‖antilinearRealPart A‖ := by
      rw [hnormA1, Metric.mem_closedBall, dist_self]
      norm_num
    rw [← heq, hW_eq, Metric.mem_sphere, dist_self] at h0_mem
    norm_num at h0_mem
  exact ⟨hp, hW_ne, fun hiff ↦ hW_ne (hiff.mp hp)⟩

end Counterexamples

end Papers.arxiv_2508_04347
