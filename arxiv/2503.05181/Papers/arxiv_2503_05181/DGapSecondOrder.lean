module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangyu Lin, Toshiyuki Ohtsuka, "A Gap
   Penalty Reformulation for Mathematical Programming with Complementarity Constraints:
   Convergence Analysis", arXiv:2503.05181, https://arxiv.org/abs/2503.05181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05181.DGapProperties
public import Papers.arxiv_2503_05181.DirectionalOpt

/-!
# Second-Order Directional Derivatives of the D-Gap Function

Formalization of the second-order directional derivative identities for the scalar D-gap
function `δ^{ab}(x, y)` and the vector D-gap function `φ^{ab}(λ, η)` in Section IV.C of
Kangyu Lin and Toshiyuki Ohtsuka, *"A Gap Penalty Reformulation for Mathematical Programming with
Complementarity Constraints: Convergence Analysis"* (`arXiv:2503.05181`), proved under standard
Lean axioms:

- `hasSecondDirDeriv_scalarDGap`, `secondDirDeriv_scalarDGap_sub_firstDirDeriv`: general formula
  for `D^2(δ^{ab}(x, y); (dx, dy), (dx, dy)) - D(δ^{ab}(x, y); (dx, dy))` via Proposition 3.
- `secondDirDeriv_scalarDGap_sub_firstDirDeriv_gt_gt`, `_eq_gt`, `_gt_eq`, `_lt_gt`, `_lt_lt`,
  `_eq_lt`, `_lt_eq`, `_gt_lt`: all eight branches of `root.tex`, eq. `(40)`.
- `wedge2_quad_neg`, `wedge4_quad_nonneg`: strict negativity in the open wedge `a x < y < b x` when
  `dx * dy < 0` and nonnegativity in the open wedge `b x < y < a x` (`root.tex`, Section IV.C).
- `hasSecondDirDeriv_dGap`, `secondDirDeriv_dGap_sub_firstDirDeriv`, `secondDirDeriv_gapObj`:
  coordinatewise expansion `root.tex`, eq. `(39)`.

## Main declarations

- `Papers.arxiv_2503_05181.hasSecondDirDeriv_scalarDGap`
- `Papers.arxiv_2503_05181.secondDirDeriv_scalarDGap_sub_firstDirDeriv`
- `Papers.arxiv_2503_05181.wedge2_quad_neg`
- `Papers.arxiv_2503_05181.wedge4_quad_nonneg`
- `Papers.arxiv_2503_05181.secondDirDeriv_dGap_sub_firstDirDeriv`
- `Papers.arxiv_2503_05181.secondDirDeriv_gapObj`

## Source correspondence

- `root.tex`, eqs. `(39)`–`(40)` (`root.tex:601-631`) and Section IV.C quadratic inequalities:
  `hasSecondDirDeriv_scalarDGap`, `secondDirDeriv_scalarDGap_sub_firstDirDeriv`,
  `secondDirDeriv_scalarDGap_sub_firstDirDeriv_gt_gt` through `_gt_lt`,
  `wedge2_quad_neg`, `wedge4_quad_nonneg`, `secondDirDeriv_dGap_sub_firstDirDeriv`,
  `secondDirDeriv_gapObj`.
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_2503_05181

section ScalarSecondOrder

private noncomputable def affineLineCLM (c : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ

@[simp] private theorem affineLineCLM_apply (c : ℝ) (q : ℝ × ℝ) :
    affineLineCLM c q = q.2 - c * q.1 := by
  simp [affineLineCLM, smul_eq_mul]

private theorem hasSecondDirDeriv_snd_sq (q d : ℝ × ℝ) :
    HasSecondDirDeriv (fun p : ℝ × ℝ ↦ p.2 ^ 2) q d d (2 * q.2 * d.2 + d.2 ^ 2) := by
  have h1 : HasFirstDirDeriv (fun p : ℝ × ℝ ↦ p.2 ^ 2) q d (2 * q.2 * d.2) := by
    have hd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
        ((2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * q.2) q.2 := by
        convert (hasDerivAt_id q.2).mul (hasDerivAt_id q.2) using 1
        · ext x; simp [sq]
        · simp [two_mul]
      exact hsq.comp_hasFDerivAt q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hfd := hasFirstDirDeriv_of_differentiableAt hd.differentiableAt d
    rw [hd.fderiv] at hfd
    simpa [smul_eq_mul] using hfd
  refine ⟨2 * q.2 * d.2, h1, ?_⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (((q + t • d + (t ^ 2) • d).2) ^ 2 - q.2 ^ 2 - t * (2 * q.2 * d.2)) / t ^ 2 =
        2 * q.2 * d.2 + (1 + 2 * t + t ^ 2) * d.2 ^ 2 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp [ht0]
    ring
  have hlim : Tendsto (fun t : ℝ ↦ 2 * q.2 * d.2 + (1 + 2 * t + t ^ 2) * d.2 ^ 2) (𝓝[>] 0)
      (𝓝 (2 * q.2 * d.2 + (1 + 2 * (0 : ℝ) + (0 : ℝ) ^ 2) * d.2 ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ 2 * q.2 * d.2 + (1 + 2 * t + t ^ 2) * d.2 ^ 2) := by
      fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    one_mul] at hlim
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

private theorem hasSecondDirDeriv_max_sub_sq (c : ℝ) (q d : ℝ × ℝ) :
    HasSecondDirDeriv (fun p : ℝ × ℝ ↦ (max (0 : ℝ) (p.2 - c * p.1)) ^ 2) q d d
      (if 0 < q.2 - c * q.1 then 2 * (q.2 - c * q.1) * (d.2 - c * d.1) + (d.2 - c * d.1) ^ 2
       else if q.2 - c * q.1 = 0 then (max (0 : ℝ) (d.2 - c * d.1)) ^ 2
       else 0) := by
  have hfun : (fun p : ℝ × ℝ ↦ (max (0 : ℝ) (p.2 - c * p.1)) ^ 2) =
      fun p : ℝ × ℝ ↦ (max (affineLineCLM c p + 0) (0 : ℝ)) ^ 2 := by
    ext p
    rw [affineLineCLM_apply, add_zero, max_comm]
  rw [hfun]
  simpa only [affineLineCLM_apply, add_zero] using
    hasSecondDirDeriv_max_affine_sq (affineLineCLM c) 0 q d

/-- Second-order directional derivative of `δ^{ab}(x, y)` in direction `(dx, dy)` along `(d, d)`. -/
theorem hasSecondDirDeriv_scalarDGap (a b : ℝ) (q d : ℝ × ℝ) :
    HasSecondDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) q d d
      (((b - a) / (2 * a * b)) * (2 * q.2 * d.2 + d.2 ^ 2) -
        (1 / (2 * a)) *
          (if 0 < q.2 - a * q.1 then 2 * (q.2 - a * q.1) * (d.2 - a * d.1) + (d.2 - a * d.1) ^ 2
           else if q.2 - a * q.1 = 0 then (max (0 : ℝ) (d.2 - a * d.1)) ^ 2
           else 0) +
        (1 / (2 * b)) *
          (if 0 < q.2 - b * q.1 then 2 * (q.2 - b * q.1) * (d.2 - b * d.1) + (d.2 - b * d.1) ^ 2
           else if q.2 - b * q.1 = 0 then (max (0 : ℝ) (d.2 - b * d.1)) ^ 2
           else 0)) := by
  have hfun : (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) =
      fun p : ℝ × ℝ ↦
        (((b - a) / (2 * a * b)) * p.2 ^ 2 -
          (1 / (2 * a)) * (max (0 : ℝ) (p.2 - a * p.1)) ^ 2) +
          (1 / (2 * b)) * (max (0 : ℝ) (p.2 - b * p.1)) ^ 2 := by
    ext p; exact scalarDGap_def a b p.1 p.2
  rw [hfun]
  exact (((hasSecondDirDeriv_snd_sq q d).const_mul ((b - a) / (2 * a * b))).sub
    ((hasSecondDirDeriv_max_sub_sq a q d).const_mul (1 / (2 * a)))).add
      ((hasSecondDirDeriv_max_sub_sq b q d).const_mul (1 / (2 * b)))

/-- Unified formula for `D^2(δ^{ab}(x, y); (dx, dy), (dx, dy)) - D(δ^{ab}(x, y); (dx, dy))`. -/
theorem secondDirDeriv_scalarDGap_sub_firstDirDeriv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (q d : ℝ × ℝ) :
    secondDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) q d d -
      firstDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) q d =
      ((b - a) / (2 * a * b)) * d.2 ^ 2 -
        (1 / (2 * a)) *
          (if 0 < q.2 - a * q.1 then (d.2 - a * d.1) ^ 2
           else if q.2 - a * q.1 = 0 then (max (0 : ℝ) (d.2 - a * d.1)) ^ 2
           else 0) +
        (1 / (2 * b)) *
          (if 0 < q.2 - b * q.1 then (d.2 - b * d.1) ^ 2
           else if q.2 - b * q.1 = 0 then (max (0 : ℝ) (d.2 - b * d.1)) ^ 2
           else 0) := by
  have hd2 := (hasSecondDirDeriv_scalarDGap a b q d).secondDirDeriv_eq
  have hd1 := (hasFirstDirDeriv_of_differentiableAt
    ((hasFDerivAt_scalarDGap ha hb q).differentiableAt) d).firstDirDeriv_eq
  rw [hd2, hd1, fderiv_scalarDGap_apply ha hb q d]
  simp only [scalarDGapGradLam_apply, scalarDGapGradEta_apply]
  have hmax_a : max (0 : ℝ) (q.2 - a * q.1) =
      if 0 < q.2 - a * q.1 then q.2 - a * q.1 else 0 := by
    rcases lt_trichotomy (q.2 - a * q.1) 0 with h | h | h
    · rw [max_eq_left h.le, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h.le)]
    · rw [h, max_self, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl 0)]
    · rw [max_eq_right h.le, ite_eq_left_iff.mpr fun hlt ↦ absurd h hlt]
  have hmax_b : max (0 : ℝ) (q.2 - b * q.1) =
      if 0 < q.2 - b * q.1 then q.2 - b * q.1 else 0 := by
    rcases lt_trichotomy (q.2 - b * q.1) 0 with h | h | h
    · rw [max_eq_left h.le, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h.le)]
    · rw [h, max_self, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl 0)]
    · rw [max_eq_right h.le, ite_eq_left_iff.mpr fun hlt ↦ absurd h hlt]
  rw [hmax_a, hmax_b]
  split_ifs <;> · field_simp [ha, hb]; ring

/-- Branch 1 of eq. `(40)`: `y > b x` and `y > a x`. -/
theorem secondDirDeriv_scalarDGap_sub_firstDirDeriv_gt_gt {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y dx dy : ℝ} (hby : b * x < y) (hay : a * x < y) :
    secondDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) (dx, dy) -
      firstDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) =
      ((b - a) / 2) * dx ^ 2 := by
  rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv ha hb (x, y) (dx, dy)]
  split_ifs <;> · first | linarith | (field_simp [ha, hb]; ring)

/-- Branch 2 of eq. `(40)`: `y = b x` and `y > a x`. -/
theorem secondDirDeriv_scalarDGap_sub_firstDirDeriv_eq_gt {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y dx dy : ℝ} (hby : y = b * x) (hay : a * x < y) :
    secondDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) (dx, dy) -
      firstDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) =
      ((b - a) / 2) * dx ^ 2 - (1 / (2 * b)) * (dy - b * dx) ^ 2 +
        (1 / (2 * b)) * (max (0 : ℝ) (dy - b * dx)) ^ 2 := by
  have hpos : 0 < b * x - a * x := sub_pos.mpr (hby ▸ hay)
  rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv ha hb (x, y) (dx, dy), hby]
  simp only [sub_self, lt_irrefl, ↓reduceIte, hpos]
  field_simp [ha, hb]
  ring

/-- Branch 3 of eq. `(40)`: `y > b x` and `y = a x`. -/
theorem secondDirDeriv_scalarDGap_sub_firstDirDeriv_gt_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y dx dy : ℝ} (hby : b * x < y) (hay : y = a * x) :
    secondDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) (dx, dy) -
      firstDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) =
      ((b - a) / 2) * dx ^ 2 + (1 / (2 * a)) * (dy - a * dx) ^ 2 -
        (1 / (2 * a)) * (max (0 : ℝ) (dy - a * dx)) ^ 2 := by
  have hpos : 0 < a * x - b * x := sub_pos.mpr (hay ▸ hby)
  rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv ha hb (x, y) (dx, dy), hay]
  simp only [sub_self, lt_irrefl, ↓reduceIte, hpos]
  field_simp [ha, hb]
  ring

/-- Branch 4 of eq. `(40)`: `y < b x` and `y > a x`. -/
theorem secondDirDeriv_scalarDGap_sub_firstDirDeriv_lt_gt {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y dx dy : ℝ} (hby : y < b * x) (hay : a * x < y) :
    secondDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) (dx, dy) -
      firstDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) =
      -(a / 2) * dx ^ 2 + dx * dy - (1 / (2 * b)) * dy ^ 2 := by
  rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv ha hb (x, y) (dx, dy)]
  split_ifs <;> · first | linarith | (field_simp [ha, hb]; ring)

/-- Branch 5 of eq. `(40)`: `y < b x` and `y < a x`. -/
theorem secondDirDeriv_scalarDGap_sub_firstDirDeriv_lt_lt {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y dx dy : ℝ} (hby : y < b * x) (hay : y < a * x) :
    secondDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) (dx, dy) -
      firstDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) =
      ((b - a) / (2 * a * b)) * dy ^ 2 := by
  rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv ha hb (x, y) (dx, dy)]
  split_ifs <;> linarith

/-- Branch 6 of eq. `(40)`: `y = b x` and `y < a x`. -/
theorem secondDirDeriv_scalarDGap_sub_firstDirDeriv_eq_lt {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y dx dy : ℝ} (hby : y = b * x) (hay : y < a * x) :
    secondDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) (dx, dy) -
      firstDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) =
      ((b - a) / (2 * a * b)) * dy ^ 2 + (1 / (2 * b)) * (max (0 : ℝ) (dy - b * dx)) ^ 2 := by
  have hneg : ¬ (0 < b * x - a * x) := not_lt.mpr (sub_nonpos.mpr (hby ▸ hay).le)
  have hne : b * x - a * x ≠ 0 := sub_ne_zero.mpr (hby ▸ hay).ne
  rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv ha hb (x, y) (dx, dy), hby]
  simp only [sub_self, lt_irrefl, ↓reduceIte, hneg, hne]
  ring

/-- Branch 7 of eq. `(40)`: `y < b x` and `y = a x`. -/
theorem secondDirDeriv_scalarDGap_sub_firstDirDeriv_lt_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y dx dy : ℝ} (hby : y < b * x) (hay : y = a * x) :
    secondDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) (dx, dy) -
      firstDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) =
      ((b - a) / (2 * a * b)) * dy ^ 2 - (1 / (2 * a)) * (max (0 : ℝ) (dy - a * dx)) ^ 2 := by
  have hneg : ¬ (0 < a * x - b * x) := not_lt.mpr (sub_nonpos.mpr (hay ▸ hby).le)
  have hne : a * x - b * x ≠ 0 := sub_ne_zero.mpr (hay ▸ hby).ne
  rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv ha hb (x, y) (dx, dy), hay]
  simp only [sub_self, lt_irrefl, ↓reduceIte, hneg, hne]
  ring

/-- Branch 8 of eq. `(40)`: `y > b x` and `y < a x`. -/
theorem secondDirDeriv_scalarDGap_sub_firstDirDeriv_gt_lt {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y dx dy : ℝ} (hby : b * x < y) (hay : y < a * x) :
    secondDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) (dx, dy) -
      firstDirDeriv (fun p : ℝ × ℝ ↦ scalarDGap a b p.1 p.2) (x, y) (dx, dy) =
      (b / 2) * dx ^ 2 - dx * dy + (1 / (2 * a)) * dy ^ 2 := by
  rw [secondDirDeriv_scalarDGap_sub_firstDirDeriv ha hb (x, y) (dx, dy)]
  split_ifs <;> · first | linarith | (field_simp [ha, hb]; ring)

/-- Strict negativity of the Branch 4 quadratic form in `Theorem 3` (`root.tex`, Section IV.C):
for `0 < a < b` and `dx * dy < 0`, `-(a / 2) * dx ^ 2 + dx * dy - (1 / (2 * b)) * dy ^ 2 < 0`. -/
theorem wedge2_quad_neg {a b dx dy : ℝ} (ha : 0 < a) (hab : a < b) (hprod : dx * dy < 0) :
    -(a / 2) * dx ^ 2 + dx * dy - (1 / (2 * b)) * dy ^ 2 < 0 := by
  have hb : 0 < b := lt_trans ha hab
  have hdx : dx ≠ 0 := by intro h; simp [h] at hprod
  have hdy : dy ≠ 0 := by intro h; simp [h] at hprod
  have h1 : 0 < (a / 2) * dx ^ 2 := mul_pos (half_pos ha) (sq_pos_of_ne_zero hdx)
  have h2 : 0 < (1 / (2 * b)) * dy ^ 2 :=
    mul_pos (one_div_pos.mpr (by positivity)) (sq_pos_of_ne_zero hdy)
  linarith

/-- Nonnegativity of the Branch 8 quadratic form in `Theorem 3` (`root.tex`, Section IV.C):
for `0 < a < b` and all `dx, dy : ℝ`, `(b / 2) * dx ^ 2 - dx * dy + (1 / (2 * a)) * dy ^ 2 ≥ 0`. -/
theorem wedge4_quad_nonneg {a b dx dy : ℝ} (ha : 0 < a) (hab : a < b) :
    0 ≤ (b / 2) * dx ^ 2 - dx * dy + (1 / (2 * a)) * dy ^ 2 := by
  have hsq : 0 ≤ (a * dx - dy) ^ 2 := sq_nonneg _
  have hdx : 0 ≤ dx ^ 2 := sq_nonneg _
  have hid : 2 * a * ((b / 2) * dx ^ 2 - dx * dy + (1 / (2 * a)) * dy ^ 2) =
      (a * dx - dy) ^ 2 + a * (b - a) * dx ^ 2 := by
    field_simp [ha.ne']
    ring
  have hpos : 0 ≤ 2 * a * ((b / 2) * dx ^ 2 - dx * dy + (1 / (2 * a)) * dy ^ 2) := by
    rw [hid]
    have hba : 0 ≤ a * (b - a) * dx ^ 2 := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hab.le)) hdx
    linarith
  nlinarith

end ScalarSecondOrder

section VectorSecondOrder

/-- Existence of second-order directional derivative for `dGap a b` along `(d, d)`. -/
theorem hasSecondDirDeriv_dGap {nLam : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (q d : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam)) :
    HasSecondDirDeriv (fun p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦
      dGap a b p.1 p.2) q d d
      (∑ i : Fin nLam,
        secondDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
          (q.1 i, q.2 i) (d.1 i, d.2 i) (d.1 i, d.2 i)) := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦
      dGap a b p.1 p.2) =
      fun p ↦ ∑ i : Fin nLam,
        (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2) (coordPairCLM i p) := by
    ext p
    simp only [coordPairCLM_apply]
    exact dGap_eq_sum_scalarDGap ha hb p.1 p.2
  rw [hfun]
  refine HasSecondDirDeriv.sum Finset.univ fun i _ ↦ ?_
  have hi := (hasSecondDirDeriv_scalarDGap a b (coordPairCLM i q) (coordPairCLM i d)).comp_clm
    (coordPairCLM i)
  convert hi using 1
  simpa only [coordPairCLM_apply] using
    (hasSecondDirDeriv_scalarDGap a b (q.1 i, q.2 i) (d.1 i, d.2 i)).secondDirDeriv_eq

/-- Coordinatewise decomposition of `D^2(φ^{ab}(λ, η); d, d) - D(φ^{ab}(λ, η); d)`. -/
theorem secondDirDeriv_dGap_sub_firstDirDeriv {nLam : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (q d : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam)) :
    secondDirDeriv (fun p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦
      dGap a b p.1 p.2) q d d -
      firstDirDeriv (fun p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦
        dGap a b p.1 p.2) q d =
      ∑ i : Fin nLam,
        (secondDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
          (q.1 i, q.2 i) (d.1 i, d.2 i) (d.1 i, d.2 i) -
          firstDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
            (q.1 i, q.2 i) (d.1 i, d.2 i)) := by
  have hd2 := (hasSecondDirDeriv_dGap ha hb q d).secondDirDeriv_eq
  have hd1 := (hasFirstDirDeriv_of_differentiableAt
    ((hasFDerivAt_dGap ha hb q).differentiableAt) d).firstDirDeriv_eq
  rw [hd2, hd1, fderiv_dGap_apply ha hb q d, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := (hasFirstDirDeriv_of_differentiableAt
    ((hasFDerivAt_scalarDGap ha hb (q.1 i, q.2 i)).differentiableAt)
    (d.1 i, d.2 i)).firstDirDeriv_eq
  rw [h1, fderiv_scalarDGap_apply ha hb (q.1 i, q.2 i) (d.1 i, d.2 i)]

/-- Expansion of `D^2(J(z) + μ φ^{ab}(λ, η); d, d)` (`root.tex`, eq. `(39)`):
when `∇_z(J(z) + μ φ^{ab}(λ, η)) d = 0` (in particular for `d ∈ C(z)` at a stationary point `z`),
`D^2(J(z) + μ φ^{ab}(λ, η); d, d) = μ ∑ i, (D^2(δ^{ab}(λ_i, η_i)) - D(δ^{ab}(λ_i, η_i))) +
(1 / 2) D^2 J(z)(d, d)`. -/
theorem secondDirDeriv_gapObj {nx nLam : ℕ} {J : MPCCPoint nx nLam → ℝ}
    {a b μ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {z d : MPCCPoint nx nLam}
    (hJ : ContDiffAt ℝ 2 J z)
    (hstat_d : fderiv ℝ J z d +
      μ * fderiv ℝ (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) z d = 0) :
    secondDirDeriv (fun y : MPCCPoint nx nLam ↦ J y + μ * dGap a b y.2.1 y.2.2) z d d =
      μ * ∑ i : Fin nLam,
        (secondDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
          (z.2.1 i, z.2.2 i) (d.2.1 i, d.2.2 i) (d.2.1 i, d.2.2 i) -
          firstDirDeriv (fun r : ℝ × ℝ ↦ scalarDGap a b r.1 r.2)
            (z.2.1 i, z.2.2 i) (d.2.1 i, d.2.2 i)) +
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ J) z d d := by
  let projLamEta : MPCCPoint nx nLam →L[ℝ]
      EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx))
      (EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam))
  have hpen_d2 : HasSecondDirDeriv (fun y : MPCCPoint nx nLam ↦ μ * dGap a b y.2.1 y.2.2) z d d
      (μ * secondDirDeriv (fun p ↦ dGap a b p.1 p.2) z.2 d.2 d.2) := by
    have hi := ((hasSecondDirDeriv_dGap ha hb z.2 d.2).comp_clm projLamEta).const_mul μ
    convert hi using 1
    · ext y; rfl
    · rw [(hasSecondDirDeriv_dGap ha hb z.2 d.2).secondDirDeriv_eq]
  have hJ_d2 := hasSecondDirDeriv_of_contDiffAt_two hJ d d
  have htot := hJ_d2.add hpen_d2
  rw [htot.secondDirDeriv_eq]
  have hpen_d1 : fderiv ℝ (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2) z d =
      firstDirDeriv (fun p ↦ dGap a b p.1 p.2) z.2 d.2 := by
    have hd_comp : HasFDerivAt (fun y : MPCCPoint nx nLam ↦ dGap a b y.2.1 y.2.2)
        ((∑ i : Fin nLam,
          (scalarDGapGradLam a b (z.2.1 i) (z.2.2 i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            scalarDGapGradEta a b (z.2.1 i) (z.2.2 i) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (coordPairCLM i)).comp projLamEta) z :=
      (hasFDerivAt_dGap ha hb z.2).comp z projLamEta.hasFDerivAt
    have h1 := (hasFirstDirDeriv_of_differentiableAt
      ((hasFDerivAt_dGap ha hb z.2).differentiableAt) d.2).firstDirDeriv_eq
    rw [hd_comp.fderiv, h1, fderiv_dGap_apply ha hb z.2 d.2]
    simp [projLamEta]
  rw [hpen_d1] at hstat_d
  rw [← secondDirDeriv_dGap_sub_firstDirDeriv ha hb z.2 d.2]
  linarith

end VectorSecondOrder

end Papers.arxiv_2503_05181
