module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Orabona, Ryan D'Orazio, "New
   Perspectives on the Polyak Stepsize: Surrogate Functions and Negative Results",
   arXiv:2505.20219 (v2), https://arxiv.org/abs/2505.20219v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20219.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.IntermediateValue

/-!
# Instability and Bounded-Stepsize Subregions for the Deterministic Polyak Map

Negative results for `detPolyakMap h G` when `h > 0` (`arXiv:2505.20219v2`, Section 6 and
Appendix E).

## Main declarations

* `Papers.arxiv_2505_20219.sub_lt_mul_iff_sub_lt_div_add_one_mul`: gap equivalence
  `a - b < c * b ↔ a - b < (c / (c + 1)) * a` for `-1 < c`.
* `Papers.arxiv_2505_20219.mu_le_four_mul_of_selfBounded_quadGrowth`,
  `Papers.arxiv_2505_20219.detPolyakMap_eq_self_iff_of_quadGrowth`,
  `Papers.arxiv_2505_20219.norm_detPolyakMap_sub_gt_of_quadGrowth`,
  `Papers.arxiv_2505_20219.nonempty_unstableRegion_quadGrowth`: `μ ≤ 4 * L`, unique fixed
  point, local expansion, and nonemptiness under self-boundedness and quadratic growth.
* `Papers.arxiv_2505_20219.mu_le_lipschitz_of_hasSharpMin`,
  `Papers.arxiv_2505_20219.detPolyakMap_eq_self_iff_of_sharpMin`,
  `Papers.arxiv_2505_20219.norm_detPolyakMap_sub_gt_of_sharpMin`,
  `Papers.arxiv_2505_20219.nonempty_unstableRegion_sharpMin`: sharp-minimum counterparts.
* `Papers.arxiv_2505_20219.not_isQuasiFirmlyNonexpansive_of_quadGrowth`,
  `Papers.arxiv_2505_20219.not_isQuasiFirmlyNonexpansive_of_sharpMin`: failure of
  quasi-firm non-expansiveness.
* `Papers.arxiv_2505_20219.detPolyakStepsize_lt_of_sharpMin`,
  `Papers.arxiv_2505_20219.detPolyakStepsize_le_of_quadGrowth_subregion`,
  `Papers.arxiv_2505_20219.nonempty_subregion_quadGrowth`,
  `Papers.arxiv_2505_20219.exists_bounded_subregion_of_sharpMin`,
  `Papers.arxiv_2505_20219.exists_bounded_subregion_of_quadGrowth`: stepsize bounds on
  nonempty subregions of the unstable regions.

## Source correspondence (`main.tex`, `arXiv:2505.20219v2`)

* Lemma 4 (`\label{thm:unstable-gap}`, `1379-1392`): `sub_lt_mul_iff_sub_lt_div_add_one_mul`.
* Proposition 1 (`\label{thm:local-unstable}`, `580-586, 1396-1430`):
  `mu_le_four_mul_of_selfBounded_quadGrowth`, `detPolyakMap_eq_self_iff_of_quadGrowth`,
  `norm_detPolyakMap_sub_gt_of_quadGrowth`, `nonempty_unstableRegion_quadGrowth`.
* Proposition (`\label{thm:local-unstable-nonsmooth}`, `1432-1456`):
  `mu_le_lipschitz_of_hasSharpMin`, `detPolyakMap_eq_self_iff_of_sharpMin`,
  `norm_detPolyakMap_sub_gt_of_sharpMin`, `nonempty_unstableRegion_sharpMin`.
* Remark (`595-602`): `not_isQuasiFirmlyNonexpansive_of_quadGrowth`,
  `not_isQuasiFirmlyNonexpansive_of_sharpMin`.
* Proposition 3 (`\label{thm:bounded-unstable}`, `1495-1520`):
  `detPolyakStepsize_lt_of_sharpMin`, `detPolyakStepsize_le_of_quadGrowth_subregion`,
  `nonempty_subregion_quadGrowth`, `exists_bounded_subregion_of_sharpMin`,
  `exists_bounded_subregion_of_quadGrowth`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2505_20219

/-! ### Suboptimality gap equivalence -/

section GapEquivalence

/-- For real numbers `a`, `b`, and `c` with `-1 < c`, `a - b < c * b` is equivalent to
`a - b < (c / (c + 1)) * a`. -/
theorem sub_lt_mul_iff_sub_lt_div_add_one_mul {a b c : ℝ} (hc : -1 < c) :
    a - b < c * b ↔ a - b < (c / (c + 1)) * a := by
  have hc1 : 0 < c + 1 := by linarith
  have hne : c + 1 ≠ 0 := hc1.ne'
  constructor
  · intro h
    have hdiv := div_lt_div_of_pos_right (by linarith : (c + 1) * (a - b) < c * a) hc1
    rw [mul_div_cancel_left₀ _ hne] at hdiv
    simpa [div_mul_eq_mul_div] using hdiv
  · intro h
    have hmul := mul_lt_mul_of_pos_left h hc1
    have hrhs : (c + 1) * ((c / (c + 1)) * a) = c * a := by field_simp
    linarith

private lemma mul_div_sub_lt_of_sub_lt {a b μ D : ℝ} (hμ : 0 < μ) (hD : 0 < D - μ)
    (h : a - b < b * (μ / (D - μ))) : (D / μ) * (a - b) < a := by
  have h1 := (sub_lt_mul_iff_sub_lt_div_add_one_mul (by linarith [div_pos hμ hD])).mp
    (by rwa [mul_comm])
  have hD_pos : 0 < D := by linarith
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hsub_ne : D - μ ≠ 0 := hD.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hfrac : (μ / (D - μ)) / (μ / (D - μ) + 1) = μ / D := by field_simp; ring
  rw [hfrac] at h1
  have hmul := mul_lt_mul_of_pos_left h1 (div_pos hD_pos hμ)
  have hcancel : (D / μ) * ((μ / D) * a) = a := by field_simp
  rwa [hcancel] at hmul

end GapEquivalence

/-! ### Core subdifferential, expansion, and nonexpansiveness helpers -/

section CoreHelpers

private lemma add_smul_ne_self {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {xStar v : H} {t : ℝ} (ht : t ≠ 0) (hv : v ≠ 0) : xStar + t • v ≠ xStar := fun heq ↦
  (smul_eq_zero.mp (by rw [← add_sub_cancel_left xStar (t • v), heq, sub_self])).elim ht hv

private lemma eq_zero_of_detPolyakMap_eq_self {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {h : H → ℝ} {G : H → H} {x : H} (hx_pos : 0 < h x) (hfix : detPolyakMap h G x = x) :
    G x = 0 := by
  by_contra hgx
  rw [detPolyakMap_of_ne_zero h G hgx, sub_eq_self] at hfix
  rcases smul_eq_zero.mp hfix with hcoef | hzero
  · have hx0 := (div_eq_zero_iff.mp hcoef).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hgx)).ne'
    linarith
  · exact hgx hzero

private lemma not_isQuasiFirmlyNonexpansive_of_exists_gt {H : Type*} [SeminormedAddCommGroup H]
    {T : H → H} {xStar : H} (hfix : T xStar = xStar)
    (hex : ∃ x : H, ‖x - xStar‖ < ‖T x - xStar‖) :
    ¬ IsQuasiFirmlyNonexpansive T := by
  intro hq
  obtain ⟨x, hx⟩ := hex
  have hsq :=
    ((isQuasiFirmlyNonexpansive_iff.mp hq) xStar hfix x).trans (sub_le_self _ (sq_nonneg _))
  nlinarith [norm_nonneg (x - xStar), norm_nonneg (T x - xStar)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every function with a nonempty global subdifferential at every point is convex on `Set.univ`. -/
theorem convexOn_of_forall_mem_subdifferential {h : H → ℝ}
    (hsub : ∀ x : H, (TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x).Nonempty) :
    ConvexOn ℝ univ h := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : H := a • x + b • y
  obtain ⟨g, hg⟩ := hsub z
  have hcomb := add_le_add
    (mul_le_mul_of_nonneg_left (apply_add_inner_le_of_mem_subdifferential hg x) ha)
    (mul_le_mul_of_nonneg_left (apply_add_inner_le_of_mem_subdifferential hg y) hb)
  have hzero : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z := by module
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hlin : a * ⟪g, x - z⟫ + b * ⟪g, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hzero,
      inner_zero_right]
  have hhz : a * h z + b * h z = h z := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]; linarith

private lemma sub_le_norm_mul_of_mem_subdifferential {h : H → ℝ} {xStar x g : H}
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x) :
    h x - h xStar ≤ ‖g‖ * ‖x - xStar‖ := by
  have h1 := apply_add_inner_le_of_mem_subdifferential hg xStar
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at h1
  exact (by linarith : h x - h xStar ≤ ⟪g, x - xStar⟫).trans (real_inner_le_norm _ _)

/-- For an `L`-self-bounded function `h` with global minimizer `xStar`, any point `x` with a
subgradient `g ∈ ∂h(x)` satisfies `h x - h xStar ≤ 2 * L * ‖x - xStar‖ ^ 2`. -/
theorem sub_le_two_mul_norm_sq_of_selfBounded {h : H → ℝ} {xStar x g : H} {L : ℝ}
    (hsb : IsSelfBounded h L) (hmin : IsMinOn h univ xStar)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x) :
    h x - h xStar ≤ 2 * L * ‖x - xStar‖ ^ 2 := by
  have hnonneg : 0 ≤ h x - h xStar := sub_nonneg.mpr (hmin (mem_univ x))
  rcases hnonneg.eq_or_lt with hzero | hpos
  · rw [← hzero]; exact mul_nonneg (mul_nonneg zero_le_two hsb.nonneg) (sq_nonneg _)
  · have hsq : (h x - h xStar) ^ 2 ≤ ‖g‖ ^ 2 * ‖x - xStar‖ ^ 2 := by
      simpa [mul_pow] using
        pow_le_pow_left₀ hnonneg (sub_le_norm_mul_of_mem_subdifferential (xStar := xStar) hg) 2
    have hsb_mul := mul_le_mul_of_nonneg_right (hsb.norm_sq_le_of_isMinOn hmin hg)
      (sq_nonneg ‖x - xStar‖)
    have hmul : (h x - h xStar) * (h x - h xStar) ≤ (h x - h xStar) * (2 * L * ‖x - xStar‖ ^ 2) :=
      by linarith [sq (h x - h xStar)]
    exact le_of_mul_le_mul_left hmul hpos

private lemma norm_detPolyakMap_sub_gt_of_two_mul_norm_mul_lt {h : H → ℝ} {G : H → H}
    {xStar x : H} (hgx : G x ≠ 0) (hx_pos : 0 < h x)
    (hlt : 2 * ‖G x‖ * ‖x - xStar‖ < h x) :
    ‖x - xStar‖ < ‖detPolyakMap h G x - xStar‖ := by
  rw [detPolyakMap_of_ne_zero h G hgx]
  set α : ℝ := h x / ‖G x‖ ^ 2
  have hgn_sq_pos : 0 < ‖G x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgx)
  have hgn_sq_ne : ‖G x‖ ^ 2 ≠ 0 := hgn_sq_pos.ne'
  have hα_pos : 0 < α := div_pos hx_pos hgn_sq_pos
  have hexp := TauCeti.norm_sub_smul_sub_sq x xStar (G x) α
  have hinner := mul_le_mul_of_nonneg_left (real_inner_le_norm (G x) (x - xStar))
    (by positivity : 0 ≤ 2 * α)
  have hdiff_eq : -(2 * α * (‖G x‖ * ‖x - xStar‖)) + α ^ 2 * ‖G x‖ ^ 2 =
      α * (h x - 2 * ‖G x‖ * ‖x - xStar‖) := by dsimp only [α]; field_simp; ring
  have hgain : 0 < α * (h x - 2 * ‖G x‖ * ‖x - xStar‖) := mul_pos hα_pos (sub_pos.mpr hlt)
  have hsq_lt : ‖x - xStar‖ ^ 2 < ‖x - α • G x - xStar‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (x - xStar), norm_nonneg (x - α • G x - xStar)]

end CoreHelpers

/-! ### Instability under self-boundedness and quadratic growth -/

section QuadGrowthInstability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `h` is `L`-self-bounded, attains its global minimum at `xStar`, satisfies the quadratic
growth condition `(μ / 2) * ‖x - xStar‖ ^ 2 ≤ h x - h xStar`, and has a nonempty
subdifferential at some point `x ≠ xStar`, then `μ ≤ 4 * L`. -/
theorem mu_le_four_mul_of_selfBounded_quadGrowth {h : H → ℝ} {xStar : H} {L μ : ℝ}
    (hsb : IsSelfBounded h L) (hmin : IsMinOn h univ xStar)
    (hqg : ∀ x : H, (μ / 2) * ‖x - xStar‖ ^ 2 ≤ h x - h xStar)
    (hex : ∃ x : H, x ≠ xStar ∧
      (TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x).Nonempty) :
    μ ≤ 4 * L := by
  obtain ⟨x, hxne, g, hg⟩ := hex
  have hnorm_pos : 0 < ‖x - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxne))
  have hmul := (hqg x).trans (sub_le_two_mul_norm_sq_of_selfBounded hsb hmin hg)
  linarith [le_of_mul_le_mul_right hmul hnorm_pos]

/-- Finite-dimensional convex variant of `mu_le_four_mul_of_selfBounded_quadGrowth`. -/
theorem mu_le_four_mul_of_convexOn_selfBounded_quadGrowth [Nontrivial H] [FiniteDimensional ℝ H]
    {h : H → ℝ} {xStar : H} {L μ : ℝ} (hconv : ConvexOn ℝ univ h) (hsb : IsSelfBounded h L)
    (hmin : IsMinOn h univ xStar) (hqg : ∀ x : H, (μ / 2) * ‖x - xStar‖ ^ 2 ≤ h x - h xStar) :
    μ ≤ 4 * L := by
  obtain ⟨x, hxne⟩ := exists_ne xStar
  exact mu_le_four_mul_of_selfBounded_quadGrowth hsb hmin hqg
    ⟨x, hxne, subdifferential_nonempty_of_convexOn_finiteDimensional hconv x⟩

/-- Under strict positivity, `L`-self-boundedness, quadratic growth (`0 < μ`), and
`G y ∈ ∂h(y)` everywhere, `xStar` is the unique fixed point of `detPolyakMap h G`. -/
theorem detPolyakMap_eq_self_iff_of_quadGrowth {h : H → ℝ} {G : H → H} {xStar : H} {L μ : ℝ}
    (hxStar : 0 < h xStar) (hsb : IsSelfBounded h L) (hμ : 0 < μ)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ h y - h xStar) (hmin : IsMinOn h univ xStar)
    (hG : ∀ y : H, G y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) y)
    (x : H) :
    detPolyakMap h G x = x ↔ x = xStar := by
  constructor
  · intro hfix
    have hmin_x : h xStar ≤ h x := hmin (mem_univ x)
    have hgx := eq_zero_of_detPolyakMap_eq_self (by linarith) hfix
    have hle := apply_add_inner_le_of_mem_subdifferential (hG x) xStar
    rw [hgx, inner_zero_left, add_zero] at hle
    have hnsq : ‖x - xStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right ((hqg x).trans (by linarith))
      (half_pos hμ)
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - xStar)]))
  · intro hx; rw [hx]
    have hsq : ‖G xStar‖ ^ 2 ≤ 0 := by simpa using hsb.norm_sq_le_of_isMinOn hmin (hG xStar)
    exact detPolyakMap_of_eq_zero h G (norm_eq_zero.mp (by nlinarith [norm_nonneg (G xStar)]))

/-- Local instability of `detPolyakMap h G` under strict positivity, `L`-self-boundedness, and
`μ`-quadratic growth (`μ > 0`): every `x ≠ xStar` in `{y | h y - h xStar < h xStar *
(μ / (8 * L - μ))}` satisfies `‖x - xStar‖ < ‖detPolyakMap h G x - xStar‖`. -/
theorem norm_detPolyakMap_sub_gt_of_quadGrowth {h : H → ℝ} {G : H → H} {xStar x : H} {L μ : ℝ}
    (hxStar : 0 < h xStar) (hsb : IsSelfBounded h L) (hμ : 0 < μ)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ h y - h xStar) (hmin : IsMinOn h univ xStar)
    (hgx : G x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x)
    (hxne : x ≠ xStar) (hS : h x - h xStar < h xStar * (μ / (8 * L - μ))) :
    ‖x - xStar‖ < ‖detPolyakMap h G x - xStar‖ := by
  have hx_norm_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  have hgap_pos : 0 < h x - h xStar :=
    lt_of_lt_of_le (mul_pos (half_pos hμ) (sq_pos_of_pos hx_norm_pos)) (hqg x)
  have hx_pos : 0 < h x := by linarith
  have hμ_le := mu_le_four_mul_of_selfBounded_quadGrowth hsb hmin hqg ⟨x, hxne, ⟨G x, hgx⟩⟩
  have hL_pos : 0 < L := by linarith
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hstep1 := mul_div_sub_lt_of_sub_lt hμ (by linarith) hS
  have hmul_qg := mul_le_mul_of_nonneg_left (hqg x) (by positivity : 0 ≤ 8 * L / μ)
  have heq_qg : (8 * L / μ) * ((μ / 2) * ‖x - xStar‖ ^ 2) = 4 * L * ‖x - xStar‖ ^ 2 := by
    field_simp; ring
  have hsub := sub_le_norm_mul_of_mem_subdifferential (xStar := xStar) hgx
  have hgn_pos : 0 < ‖G x‖ := by nlinarith [norm_nonneg (G x)]
  have hg_bound : ‖G x‖ ≤ 2 * L * ‖x - xStar‖ := by
    have h1 := hsb.norm_sq_le_of_isMinOn hmin hgx
    have h2 := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * L)
    exact le_of_mul_le_mul_left (by linarith [sq ‖G x‖]) hgn_pos
  have hmul_gx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_bound zero_le_two)
    hx_norm_pos.le
  exact norm_detPolyakMap_sub_gt_of_two_mul_norm_mul_lt (norm_ne_zero_iff.mp hgn_pos.ne')
    hx_pos (by linarith)

/-- On any nontrivial real inner product space, under strict positivity, `L`-self-boundedness,
`μ`-quadratic growth (`μ > 0`), and everywhere nonempty subdifferential, the quadratic-growth
unstable region is nonempty. -/
theorem nonempty_unstableRegion_quadGrowth [Nontrivial H] {h : H → ℝ} {xStar : H} {L μ : ℝ}
    (hxStar : 0 < h xStar) (hsb : IsSelfBounded h L) (hμ : 0 < μ)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ h y - h xStar) (hmin : IsMinOn h univ xStar)
    (hsub : ∀ y : H,
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) y).Nonempty) :
    {y : H | y ≠ xStar ∧ h y - h xStar < h xStar * (μ / (8 * L - μ))}.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  obtain ⟨w, hw⟩ := exists_ne xStar
  have hμ_le := mu_le_four_mul_of_selfBounded_quadGrowth hsb hmin hqg ⟨w, hw, hsub w⟩
  have hL_pos : 0 < L := by linarith
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hv_ne : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
  set δ : ℝ := h xStar * (μ / (8 * L - μ))
  have hδ_pos : 0 < δ := mul_pos hxStar (div_pos hμ (by linarith))
  set t : ℝ := Real.sqrt (δ / (4 * L * ‖v‖ ^ 2))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hδ_pos (by positivity))
  obtain ⟨g, hg⟩ := hsub (xStar + t • v)
  have hup := sub_le_two_mul_norm_sq_of_selfBounded hsb hmin hg
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
    Real.sq_sqrt (div_nonneg hδ_pos.le (by positivity))] at hup
  have heval : 2 * L * (δ / (4 * L * ‖v‖ ^ 2) * ‖v‖ ^ 2) = δ / 2 := by field_simp; ring
  exact ⟨xStar + t • v, add_smul_ne_self ht_pos.ne' hv, by linarith⟩

/-- Continuity-at-minimizer variant of `nonempty_unstableRegion_quadGrowth`. -/
theorem nonempty_unstableRegion_quadGrowth_of_continuousAt [Nontrivial H] {h : H → ℝ} {xStar : H}
    {L μ : ℝ} (hcont : ContinuousAt h xStar) (hxStar : 0 < h xStar) (hsb : IsSelfBounded h L)
    (hμ : 0 < μ) (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ h y - h xStar)
    (hmin : IsMinOn h univ xStar)
    (hex : ∃ x : H, x ≠ xStar ∧
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x).Nonempty) :
    {y : H | y ≠ xStar ∧ h y - h xStar < h xStar * (μ / (8 * L - μ))}.Nonempty := by
  have hμ_le := mu_le_four_mul_of_selfBounded_quadGrowth hsb hmin hqg hex
  set δ : ℝ := h xStar * (μ / (8 * L - μ))
  have hδ_pos : 0 < δ := mul_pos hxStar (div_pos hμ (by linarith))
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont δ hδ_pos
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_ne : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
  set t : ℝ := r / (2 * ‖v‖)
  have ht_pos : 0 < t := div_pos hr_pos (by positivity)
  have hdist : dist (xStar + t • v) xStar < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have heq : t * ‖v‖ = r / 2 := by dsimp only [t]; field_simp
    linarith
  exact ⟨xStar + t • v, add_smul_ne_self ht_pos.ne' hv,
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hr hdist)⟩

end QuadGrowthInstability

/-! ### Instability under sharp minima and Lipschitz continuity -/

section SharpMinInstability

/-- On a nontrivial normed space, if `h` has a `μ`-sharp minimum at `xStar` and is globally
`L`-Lipschitz, then `μ ≤ L`. -/
theorem mu_le_lipschitz_of_hasSharpMin {H : Type*} [NormedAddCommGroup H] [Nontrivial H]
    {h : H → ℝ} {xStar : H} {L μ : ℝ} (hsharp : HasSharpMin h xStar μ)
    (hlip : ∀ x y : H, |h x - h y| ≤ L * ‖x - y‖) :
    μ ≤ L := by
  obtain ⟨x, hxne⟩ := exists_ne xStar
  exact le_of_mul_le_mul_right ((hsharp.le x).trans ((le_abs_self _).trans (hlip x xStar)))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hxne))

/-- On any nontrivial real normed space, under strict positivity, `L`-Lipschitzness, and
`μ`-sharp minimum at `xStar`, the sharp-minimum unstable region is nonempty. -/
theorem nonempty_unstableRegion_sharpMin {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Nontrivial H] {h : H → ℝ} {xStar : H} {L μ : ℝ} (hxStar : 0 < h xStar)
    (hlip : ∀ y z : H, |h y - h z| ≤ L * ‖y - z‖) (hsharp : HasSharpMin h xStar μ) :
    {y : H | y ≠ xStar ∧ h y - h xStar < h xStar * (μ / (2 * L - μ))}.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_ne : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
  have hμ_pos : 0 < μ := hsharp.pos
  have hμ_le := mu_le_lipschitz_of_hasSharpMin hsharp hlip
  have hL_pos : 0 < L := by linarith
  have hL_ne : L ≠ 0 := hL_pos.ne'
  set δ : ℝ := h xStar * (μ / (2 * L - μ))
  have hδ_pos : 0 < δ := mul_pos hxStar (div_pos hμ_pos (by linarith))
  set t : ℝ := δ / (2 * L * ‖v‖)
  have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
  have hup := (le_abs_self _).trans (hlip (xStar + t • v) xStar)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hup
  have hnorm : L * (t * ‖v‖) = δ / 2 := by dsimp only [t]; field_simp
  exact ⟨xStar + t • v, add_smul_ne_self ht_pos.ne' hv, by linarith⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under strict positivity, `μ`-sharp minimum at `xStar`, `G y ∈ ∂h(y)` everywhere, and
`G xStar = 0`, `xStar` is the unique fixed point of `detPolyakMap h G`. -/
theorem detPolyakMap_eq_self_iff_of_sharpMin {h : H → ℝ} {G : H → H} {xStar : H} {μ : ℝ}
    (hxStar : 0 < h xStar) (hsharp : HasSharpMin h xStar μ)
    (hG : ∀ y : H, G y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) y)
    (hGxStar : G xStar = 0) (x : H) :
    detPolyakMap h G x = x ↔ x = xStar := by
  constructor
  · intro hfix
    have hmin_x : h xStar ≤ h x := hsharp.isMinOn (mem_univ x)
    have hgx := eq_zero_of_detPolyakMap_eq_self (by linarith) hfix
    have hle := apply_add_inner_le_of_mem_subdifferential (hG x) xStar
    rw [hgx, inner_zero_left, add_zero] at hle
    exact hsharp.eq_of_le hle
  · intro hx; rw [hx]; exact detPolyakMap_of_eq_zero h G hGxStar

/-- Local instability of `detPolyakMap h G` under strict positivity, global `L`-Lipschitzness, and
`μ`-sharp minimum at `xStar`: every `x ≠ xStar` in `{y | h y - h xStar < h xStar *
(μ / (2 * L - μ))}` satisfies `‖x - xStar‖ < ‖detPolyakMap h G x - xStar‖`. -/
theorem norm_detPolyakMap_sub_gt_of_sharpMin {h : H → ℝ} {G : H → H} {xStar x : H} {L μ : ℝ}
    (hxStar : 0 < h xStar) (hlip : ∀ y z : H, |h y - h z| ≤ L * ‖y - z‖)
    (hsharp : HasSharpMin h xStar μ)
    (hgx : G x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x)
    (hxne : x ≠ xStar) (hS : h x - h xStar < h xStar * (μ / (2 * L - μ))) :
    ‖x - xStar‖ < ‖detPolyakMap h G x - xStar‖ := by
  have hx_norm_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  have hμ_pos : 0 < μ := hsharp.pos
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  have hsharp_x : μ * ‖x - xStar‖ ≤ h x - h xStar := hsharp.le x
  have hgap_pos : 0 < h x - h xStar := lt_of_lt_of_le (mul_pos hμ_pos hx_norm_pos) hsharp_x
  have hx_pos : 0 < h x := by linarith
  have hμ_le := le_of_mul_le_mul_right (hsharp_x.trans ((le_abs_self _).trans (hlip x xStar)))
    hx_norm_pos
  have hL_pos : 0 < L := by linarith
  have hstep1 := mul_div_sub_lt_of_sub_lt hμ_pos (by linarith) hS
  have hmul_sh := mul_le_mul_of_nonneg_left hsharp_x (by positivity : 0 ≤ 2 * L / μ)
  have heq_sh : (2 * L / μ) * (μ * ‖x - xStar‖) = 2 * L * ‖x - xStar‖ := by field_simp
  have hsub := sub_le_norm_mul_of_mem_subdifferential (xStar := xStar) hgx
  have hgn_pos : 0 < ‖G x‖ := by nlinarith [norm_nonneg (G x)]
  have hg_le := norm_le_of_lipschitz_of_mem_subdifferential hL_pos.le hlip hgx
  have hmul_gx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le zero_le_two)
    hx_norm_pos.le
  exact norm_detPolyakMap_sub_gt_of_two_mul_norm_mul_lt (norm_ne_zero_iff.mp hgn_pos.ne')
    hx_pos (by linarith)

end SharpMinInstability

/-! ### Failure of quasi-firm non-expansiveness -/

section QuasiFirmFailure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under strict positivity, `L`-self-boundedness, quadratic growth (`μ > 0`), and
`G y ∈ ∂h(y)` everywhere on a nontrivial space `H`, `detPolyakMap h G` is not quasi-firmly
non-expansive. -/
theorem not_isQuasiFirmlyNonexpansive_of_quadGrowth [Nontrivial H] {h : H → ℝ} {G : H → H}
    {xStar : H} {L μ : ℝ} (hxStar : 0 < h xStar) (hsb : IsSelfBounded h L) (hμ : 0 < μ)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ h y - h xStar) (hmin : IsMinOn h univ xStar)
    (hG : ∀ y : H, G y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) y) :
    ¬ IsQuasiFirmlyNonexpansive (detPolyakMap h G) := by
  have hfix := (detPolyakMap_eq_self_iff_of_quadGrowth hxStar hsb hμ hqg hmin hG xStar).mpr rfl
  obtain ⟨x, hxne, hxS⟩ :=
    nonempty_unstableRegion_quadGrowth hxStar hsb hμ hqg hmin (fun y ↦ ⟨G y, hG y⟩)
  exact not_isQuasiFirmlyNonexpansive_of_exists_gt hfix
    ⟨x, norm_detPolyakMap_sub_gt_of_quadGrowth hxStar hsb hμ hqg hmin (hG x) hxne hxS⟩

/-- Under strict positivity, `L`-Lipschitzness, `μ`-sharp minimum at `xStar`, `G y ∈ ∂h(y)`, and
fixed-point compatibility `detPolyakMap h G xStar = xStar` (which holds whenever `G xStar = 0`) on
a nontrivial space `H`, `detPolyakMap h G` is not quasi-firmly non-expansive. -/
theorem not_isQuasiFirmlyNonexpansive_of_sharpMin [Nontrivial H] {h : H → ℝ} {G : H → H}
    {xStar : H} {L μ : ℝ} (hxStar : 0 < h xStar)
    (hlip : ∀ y z : H, |h y - h z| ≤ L * ‖y - z‖) (hsharp : HasSharpMin h xStar μ)
    (hG : ∀ y : H, G y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) y)
    (hfix : detPolyakMap h G xStar = xStar) :
    ¬ IsQuasiFirmlyNonexpansive (detPolyakMap h G) := by
  obtain ⟨x, hxne, hxS⟩ := nonempty_unstableRegion_sharpMin hxStar hlip hsharp
  exact not_isQuasiFirmlyNonexpansive_of_exists_gt hfix
    ⟨x, norm_detPolyakMap_sub_gt_of_sharpMin hxStar hlip hsharp (hG x) hxne hxS⟩

end QuasiFirmFailure

/-! ### Bounded stepsizes on subregions of the unstable region -/

section BoundedSubregions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In the sharp-minimum unstable region `S = {y | y ≠ xStar ∧ h y - h xStar < c * h xStar}`
with `c = μ / (2 * L - μ)`, every `x ∈ S` satisfies `G x ≠ 0` and
`h x / ‖G x‖ ^ 2 < (c + 1) * h xStar / μ ^ 2`. -/
theorem detPolyakStepsize_lt_of_sharpMin {h : H → ℝ} {G : H → H} {xStar x : H} {L μ : ℝ}
    (hxStar : 0 < h xStar) (hsharp : HasSharpMin h xStar μ)
    (hgx : G x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x)
    (hxS : x ∈ {y : H | y ≠ xStar ∧ h y - h xStar < (μ / (2 * L - μ)) * h xStar}) :
    let c : ℝ := μ / (2 * L - μ)
    G x ≠ 0 ∧ h x / ‖G x‖ ^ 2 < (c + 1) * h xStar / μ ^ 2 := by
  obtain ⟨hxne, hgap_lt⟩ := hxS
  have hx_norm_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  have hμ_pos : 0 < μ := hsharp.pos
  have hsharp_x := hsharp.le x
  have hgap_pos : 0 < h x - h xStar := lt_of_lt_of_le (mul_pos hμ_pos hx_norm_pos) hsharp_x
  have hsub := sub_le_norm_mul_of_mem_subdifferential (xStar := xStar) hgx
  have hgn_pos : 0 < ‖G x‖ := by nlinarith [norm_nonneg (G x)]
  have hμ_le_gn : μ ≤ ‖G x‖ := le_of_mul_le_mul_right (hsharp_x.trans hsub) hx_norm_pos
  have hμ_sq_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
  refine ⟨norm_ne_zero_iff.mp hgn_pos.ne',
    (div_le_div_of_nonneg_left (by linarith : 0 ≤ h x) hμ_sq_pos
      (pow_le_pow_left₀ hμ_pos.le hμ_le_gn 2)).trans_lt
      (div_lt_div_of_pos_right (by linarith) hμ_sq_pos)⟩

/-- Strict stepsize upper bound on `S \ S_k` for `c = μ / (8 * L - μ)` and `1 < k`. -/
theorem detPolyakStepsize_lt_of_quadGrowth_subregion {h : H → ℝ} {G : H → H} {xStar x : H}
    {L μ k : ℝ} (hk : 1 < k) (hxStar : 0 < h xStar) (hμ : 0 < μ)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ h y - h xStar)
    (hgx : G x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x)
    (hxmem : x ∈ {y : H | y ≠ xStar ∧ h y - h xStar < (μ / (8 * L - μ)) * h xStar} \
      {y : H | y ≠ xStar ∧ h y - h xStar < ((μ / (8 * L - μ)) / k) * h xStar}) :
    let c : ℝ := μ / (8 * L - μ)
    G x ≠ 0 ∧ h x / ‖G x‖ ^ 2 < 2 * k * (c + 1) / (μ * c) := by
  set c : ℝ := μ / (8 * L - μ)
  obtain ⟨⟨hxne, hgap_lt⟩, hxnot⟩ := hxmem
  have hx_norm_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  have hgap_pos : 0 < h x - h xStar :=
    lt_of_lt_of_le (mul_pos (half_pos hμ) (sq_pos_of_pos hx_norm_pos)) (hqg x)
  have hc_pos : 0 < c := pos_of_mul_pos_left (hgap_pos.trans hgap_lt) hxStar.le
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hlow_gap : (c / k) * h xStar ≤ h x - h xStar := by
    by_contra! hlt; exact hxnot ⟨hxne, hlt⟩
  have hsub := sub_le_norm_mul_of_mem_subdifferential (xStar := xStar) hgx
  have hgn_pos : 0 < ‖G x‖ := by nlinarith [norm_nonneg (G x)]
  have hsq : (h x - h xStar) ^ 2 ≤ ‖G x‖ ^ 2 * ‖x - xStar‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ hgap_pos.le hsub 2
  have hmul : (μ / 2) * (h x - h xStar) ^ 2 ≤ ‖G x‖ ^ 2 * (h x - h xStar) := by
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ μ / 2)
    have h2 := mul_le_mul_of_nonneg_left (hqg x) (sq_nonneg ‖G x‖)
    linarith
  rw [sq, ← mul_assoc] at hmul
  have hden_low : (μ / 2) * ((c / k) * h xStar) ≤ ‖G x‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hlow_gap (by positivity)).trans
      (le_of_mul_le_mul_right hmul hgap_pos)
  have hden_pos : 0 < (μ / 2) * ((c / k) * h xStar) := by positivity
  have hdiv_lt := (div_le_div_of_nonneg_left (by linarith : 0 ≤ h x) hden_pos hden_low).trans_lt
    (div_lt_div_of_pos_right (by linarith : h x < (c + 1) * h xStar) hden_pos)
  have hxStar_ne : h xStar ≠ 0 := hxStar.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hrhs_eq :
      ((c + 1) * h xStar) / ((μ / 2) * ((c / k) * h xStar)) = 2 * k * (c + 1) / (μ * c) := by
    field_simp
  exact ⟨norm_ne_zero_iff.mp hgn_pos.ne', hdiv_lt.trans_eq hrhs_eq⟩

/-- Non-strict stepsize upper bound on `S \ S_k` for `c = μ / (8 * L - μ)` and `1 < k`. -/
theorem detPolyakStepsize_le_of_quadGrowth_subregion {h : H → ℝ} {G : H → H} {xStar x : H}
    {L μ k : ℝ} (hk : 1 < k) (hxStar : 0 < h xStar) (hμ : 0 < μ)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ h y - h xStar)
    (hgx : G x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h y : EReal)) x)
    (hxmem : x ∈ {y : H | y ≠ xStar ∧ h y - h xStar < (μ / (8 * L - μ)) * h xStar} \
      {y : H | y ≠ xStar ∧ h y - h xStar < ((μ / (8 * L - μ)) / k) * h xStar}) :
    let c : ℝ := μ / (8 * L - μ)
    G x ≠ 0 ∧ h x / ‖G x‖ ^ 2 ≤ 2 * k * (c + 1) / (μ * c) := by
  obtain ⟨hgne, hlt⟩ := detPolyakStepsize_lt_of_quadGrowth_subregion hk hxStar hμ hqg hgx hxmem
  exact ⟨hgne, hlt.le⟩

private lemma nonempty_subregion_of_ray_continuous {h : H → ℝ} {xStar u : H} {μ c k : ℝ}
    (hu : u ≠ 0) (hray : Continuous (fun t : ℝ ↦ h (xStar + t • u))) (hxStar : 0 < h xStar)
    (hμ : 0 < μ) (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ h y - h xStar)
    (hc : 0 < c) (hk : 1 < k) :
    ({y : H | y ≠ xStar ∧ h y - h xStar < c * h xStar} \
      {y : H | y ≠ xStar ∧ h y - h xStar < (c / k) * h xStar}).Nonempty := by
  set A : ℝ := (μ / 2) * ‖u‖ ^ 2
  have hA_pos : 0 < A := mul_pos (half_pos hμ) (sq_pos_of_pos (norm_pos_iff.mpr hu))
  have hA_ne : A ≠ 0 := hA_pos.ne'
  set T : ℝ := max 1 (c * h xStar / A)
  have hT_nonneg : 0 ≤ T := zero_le_one.trans (le_max_left _ _)
  have hT_lower : h xStar + c * h xStar ≤ h (xStar + T • u) := by
    have h1 := mul_le_mul_of_nonneg_left (by nlinarith [le_max_left 1 (c * h xStar / A)] :
      T ≤ T ^ 2) hA_pos.le
    have h2 : c * h xStar ≤ A * T := by
      calc c * h xStar = A * (c * h xStar / A) := by field_simp
        _ ≤ A * T := mul_le_mul_of_nonneg_left (le_max_right _ _) hA_pos.le
    have hqg_T := hqg (xStar + T • u)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hT_nonneg, mul_pow] at hqg_T
    have heq : (μ / 2) * (T ^ 2 * ‖u‖ ^ 2) = A * T ^ 2 := by dsimp only [A]; ring
    linarith
  set m : ℝ := ((c / k + c) / 2) * h xStar
  have hck_lt : c / k < c := div_lt_self hc hk
  have hm_low : (c / k) * h xStar < m := mul_lt_mul_of_pos_right (by linarith) hxStar
  have hm_high : m < c * h xStar := mul_lt_mul_of_pos_right (by linarith) hxStar
  have hm_pos : 0 < m := lt_trans (mul_pos (div_pos hc (zero_lt_one.trans hk)) hxStar) hm_low
  have hmem_Icc : h xStar + m ∈ Icc (h (xStar + (0 : ℝ) • u)) (h (xStar + T • u)) := by
    rw [zero_smul, add_zero]; exact ⟨by linarith, by linarith⟩
  obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc hT_nonneg hray.continuousOn hmem_Icc
  have ht_ne : t ≠ 0 := fun ht0 ↦ by
    dsimp only at ht_eq; rw [ht0, zero_smul, add_zero] at ht_eq; linarith
  exact ⟨xStar + t • u, ⟨add_smul_ne_self ht_ne hu, by linarith⟩, fun ⟨_, hlt⟩ ↦ by linarith⟩

private lemma ray_continuous_of_convexOn {h : H → ℝ} (hconv : ConvexOn ℝ univ h) (xStar u : H) :
    Continuous (fun t : ℝ ↦ h (xStar + t • u)) := by
  have hconv_ray : ConvexOn ℝ univ (fun t : ℝ ↦ h (xStar + t • u)) := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hpt : xStar + (a * t₁ + b * t₂) • u = a • (xStar + t₁ • u) + b • (xStar + t₂ • u) := by
      calc xStar + (a * t₁ + b * t₂) • u
          = (a + b) • xStar + (a * t₁ + b * t₂) • u := by rw [hab, one_smul]
        _ = a • (xStar + t₁ • u) + b • (xStar + t₂ • u) := by module
    change h (xStar + (a * t₁ + b * t₂) • u) ≤ a * h (xStar + t₁ • u) + b * h (xStar + t₂ • u)
    rw [hpt]; exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab
  exact continuousOn_univ.mp (hconv_ray.continuousOn isOpen_univ)

/-- Nonemptiness of the quadratic-growth bounded-stepsize subregion `S \ S_k` (`c = μ / (8L - μ)`,
`k > 1`) for a continuous function on a nontrivial inner product space. -/
theorem nonempty_subregion_quadGrowth [Nontrivial H] {h : H → ℝ} {xStar : H} {L μ k : ℝ}
    (hcont : Continuous h) (hxStar : 0 < h xStar) (hsb : IsSelfBounded h L) (hμ : 0 < μ)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ h y - h xStar) (hmin : IsMinOn h univ xStar)
    (hex : ∃ x : H, x ≠ xStar ∧
      (TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x).Nonempty)
    (hk : 1 < k) :
    ({y : H | y ≠ xStar ∧ h y - h xStar < (μ / (8 * L - μ)) * h xStar} \
      {y : H | y ≠ xStar ∧ h y - h xStar < ((μ / (8 * L - μ)) / k) * h xStar}).Nonempty := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hμ_le := mu_le_four_mul_of_selfBounded_quadGrowth hsb hmin hqg hex
  have hray : Continuous (fun t : ℝ ↦ h (xStar + t • u)) :=
    hcont.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact nonempty_subregion_of_ray_continuous hu hray hxStar hμ hqg (div_pos hμ (by linarith)) hk

/-- Finite-dimensional convex variant of `nonempty_subregion_quadGrowth`. -/
theorem nonempty_subregion_quadGrowth_of_finiteDimensional [Nontrivial H] [FiniteDimensional ℝ H]
    {h : H → ℝ} {xStar : H} {L μ k : ℝ} (hconv : ConvexOn ℝ univ h) (hxStar : 0 < h xStar)
    (hsb : IsSelfBounded h L) (hμ : 0 < μ)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ h y - h xStar) (hmin : IsMinOn h univ xStar)
    (hk : 1 < k) :
    ({y : H | y ≠ xStar ∧ h y - h xStar < (μ / (8 * L - μ)) * h xStar} \
      {y : H | y ≠ xStar ∧ h y - h xStar < ((μ / (8 * L - μ)) / k) * h xStar}).Nonempty := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hμ_le := mu_le_four_mul_of_convexOn_selfBounded_quadGrowth hconv hsb hmin hqg
  exact nonempty_subregion_of_ray_continuous hu (ray_continuous_of_convexOn hconv xStar u)
    hxStar hμ hqg (div_pos hμ (by linarith)) hk

/-- Existence of a nonempty subregion inside the sharp-minimum unstable region where the Polyak
stepsizes `h x / ‖G x‖ ^ 2` are uniformly bounded above. -/
theorem exists_bounded_subregion_of_sharpMin [Nontrivial H] {h : H → ℝ} {G : H → H} {xStar : H}
    {L μ : ℝ} (hxStar : 0 < h xStar) (hlip : ∀ y z : H, |h y - h z| ≤ L * ‖y - z‖)
    (hsharp : HasSharpMin h xStar μ)
    (hG : ∀ y : H, G y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) y) :
    let S : Set H := {y : H | y ≠ xStar ∧ h y - h xStar < h xStar * (μ / (2 * L - μ))}
    ∃ U ⊆ S, U.Nonempty ∧ ∃ B : ℝ, ∀ x ∈ U, G x ≠ 0 ∧ h x / ‖G x‖ ^ 2 ≤ B := by
  set S : Set H := {y : H | y ≠ xStar ∧ h y - h xStar < h xStar * (μ / (2 * L - μ))}
  refine ⟨S, Subset.rfl, nonempty_unstableRegion_sharpMin hxStar hlip hsharp,
    (μ / (2 * L - μ) + 1) * h xStar / μ ^ 2, fun x hx ↦ ?_⟩
  obtain ⟨hgne, hlt⟩ := detPolyakStepsize_lt_of_sharpMin hxStar hsharp (hG x)
    ⟨hx.1, by simpa only [mul_comm] using hx.2⟩
  exact ⟨hgne, hlt.le⟩

/-- Existence of a nonempty subregion inside the quadratic-growth unstable region where the Polyak
stepsizes `h x / ‖G x‖ ^ 2` are uniformly bounded above. -/
theorem exists_bounded_subregion_of_quadGrowth [Nontrivial H] {h : H → ℝ} {G : H → H} {xStar : H}
    {L μ : ℝ} (hxStar : 0 < h xStar) (hsb : IsSelfBounded h L) (hμ : 0 < μ)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ h y - h xStar) (hmin : IsMinOn h univ xStar)
    (hG : ∀ y : H, G y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) y) :
    let S : Set H := {y : H | y ≠ xStar ∧ h y - h xStar < h xStar * (μ / (8 * L - μ))}
    ∃ U ⊆ S, U.Nonempty ∧ ∃ B : ℝ, ∀ x ∈ U, G x ≠ 0 ∧ h x / ‖G x‖ ^ 2 ≤ B := by
  set c : ℝ := μ / (8 * L - μ)
  set S' : Set H := {y : H | y ≠ xStar ∧ h y - h xStar < c * h xStar}
  set S₂ : Set H := {y : H | y ≠ xStar ∧ h y - h xStar < (c / 2) * h xStar}
  have hconv := convexOn_of_forall_mem_subdifferential (fun y ↦ ⟨G y, hG y⟩)
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  obtain ⟨w, hwne⟩ := exists_ne xStar
  have hμ_le := mu_le_four_mul_of_selfBounded_quadGrowth hsb hmin hqg ⟨w, hwne, ⟨G w, hG w⟩⟩
  have hsub_ne : (S' \ S₂).Nonempty :=
    nonempty_subregion_of_ray_continuous hu (ray_continuous_of_convexOn hconv xStar u)
      hxStar hμ hqg (div_pos hμ (by linarith)) one_lt_two
  refine ⟨S' \ S₂, fun x hx ↦ ⟨hx.1.1, by simpa only [mul_comm] using hx.1.2⟩, hsub_ne,
    2 * 2 * (c + 1) / (μ * c), fun x hx ↦ ?_⟩
  exact detPolyakStepsize_le_of_quadGrowth_subregion one_lt_two hxStar hμ hqg (hG x) hx

end BoundedSubregions

/-! ### Non-vacuity witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Joint non-vacuity witness for the smooth/self-bounded quadratic-growth instability results on
any nontrivial real inner product space, realized by `h x = ‖x‖ ^ 2 / 2 + 1` with `G = id`. -/
theorem exists_quadGrowth_unstable_witness [Nontrivial H] :
    ∃ (h : H → ℝ) (G : H → H),
      0 < h 0 ∧ IsSelfBounded h 1 ∧ (∀ y : H, (1 / 2 : ℝ) * ‖y - 0‖ ^ 2 ≤ h y - h 0) ∧
        IsMinOn h univ 0 ∧
        (∀ y : H, G y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) y) ∧
        ¬ IsQuasiFirmlyNonexpansive (detPolyakMap h G) := by
  let h : H → ℝ := fun x ↦ ‖x‖ ^ 2 / 2 + 1
  have hh0 : h 0 = 1 := by simp [h]
  have hge1 : ∀ y : H, 1 ≤ h y := fun y ↦ by dsimp only [h]; nlinarith [sq_nonneg ‖y‖]
  have hmin : IsMinOn h univ 0 := fun y _ ↦ by rw [hh0]; exact hge1 y
  have hG : ∀ y : H, id y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) y := by
    intro y; rw [TauCeti.mem_subdifferential_coe_iff]; intro z; dsimp only [h, id_eq]
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith [norm_sub_sq_real z y, sq_nonneg ‖z - y‖]
  have hsb : IsSelfBounded h 1 := by
    rw [isSelfBounded_iff]
    have hbdd : BddBelow (range h) := ⟨1, fun _ ⟨y, hy⟩ ↦ hy ▸ hge1 y⟩
    have hinf : sInf (range h) = 1 := le_antisymm (csInf_le hbdd ⟨0, hh0⟩)
      (le_csInf (range_nonempty h) fun _ ⟨y, hy⟩ ↦ hy ▸ hge1 y)
    refine ⟨zero_le_one, hbdd, fun y g hg ↦ ?_⟩
    have hineq := apply_add_inner_le_of_mem_subdifferential hg (y + (1 / 2 : ℝ) • (g - y))
    dsimp only [h] at hineq
    rw [add_sub_cancel_left, real_inner_smul_right, norm_add_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hineq
    have hsub_sq : ⟪g - y, g - y⟫ = ‖g - y‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [inner_sub_left] at hsub_sq
    have h0 : ‖g - y‖ ^ 2 ≤ 0 := by linarith
    have hgy : g = y := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (g - y)]))
    rw [hgy, hinf]; dsimp only [h]; linarith
  have hqg : ∀ y : H, (1 / 2 : ℝ) * ‖y - 0‖ ^ 2 ≤ h y - h 0 := fun y ↦ by
    simp only [h, sub_zero, hh0]; linarith
  exact ⟨h, id, by linarith, hsb, hqg, hmin, hG,
    not_isQuasiFirmlyNonexpansive_of_quadGrowth (by linarith) hsb one_pos hqg hmin hG⟩

/-- Joint non-vacuity witness for the sharp-minimum Lipschitz instability results on any nontrivial
real inner product space, realized by `h x = ‖x‖ + 1`. -/
theorem exists_sharpMin_unstable_witness [Nontrivial H] :
    ∃ (h : H → ℝ) (G : H → H),
      0 < h 0 ∧ (∀ y z : H, |h y - h z| ≤ 1 * ‖y - z‖) ∧ HasSharpMin h 0 1 ∧
        (∀ y : H, G y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) y) ∧
        detPolyakMap h G 0 = 0 ∧ ¬ IsQuasiFirmlyNonexpansive (detPolyakMap h G) := by
  classical
  let h : H → ℝ := fun x ↦ ‖x‖ + 1
  let G : H → H := fun x ↦ if x = 0 then 0 else ‖x‖⁻¹ • x
  have hh0 : h 0 = 1 := by simp [h]
  have hlip : ∀ y z : H, |h y - h z| ≤ 1 * ‖y - z‖ := fun y z ↦ by
    simpa only [h, add_sub_add_right_eq_sub, one_mul] using abs_norm_sub_norm_le y z
  have hsharp : HasSharpMin h 0 1 := by
    rw [hasSharpMin_iff]; exact ⟨one_pos, fun y ↦ by simp [h, hh0]⟩
  have hG : ∀ y : H, G y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) y := by
    intro y; rw [TauCeti.mem_subdifferential_coe_iff]; intro z; dsimp only [h, G]
    rw [innerₗ_apply_apply, real_inner_comm]
    split_ifs with hy
    · subst hy; simp [norm_nonneg]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hy_ne : ‖y‖ ≠ 0 := hy_pos.ne'
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
      have h1 := mul_le_mul_of_nonneg_left (by linarith [real_inner_le_norm y z] :
        ⟪y, z⟫ - ‖y‖ ^ 2 ≤ ‖y‖ * ‖z‖ - ‖y‖ ^ 2) (inv_nonneg.mpr hy_pos.le)
      have h2 : ‖y‖⁻¹ * (‖y‖ * ‖z‖ - ‖y‖ ^ 2) = ‖z‖ - ‖y‖ := by field_simp
      linarith
  have hfix : detPolyakMap h G 0 = 0 := detPolyakMap_of_eq_zero h G (by simp [G])
  exact ⟨h, G, by linarith, hlip, hsharp, hG, hfix,
    not_isQuasiFirmlyNonexpansive_of_sharpMin (by linarith) hlip hsharp hG hfix⟩

end Witnesses

end Papers.arxiv_2505_20219

end
