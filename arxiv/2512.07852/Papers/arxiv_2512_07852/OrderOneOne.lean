module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Güler, Magdalena Toda,
   "Henneberg-Type Minimal Immersions in $\mathbb{R}^4$", arXiv:2512.07852 (v2),
   https://arxiv.org/abs/2512.07852. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07852.GeneralFamily

/-!
# The Order-(1,1) Henneberg-Type Minimal Surface $\mathcal{H}_{(1,1)}$ and Parameter Studies

Formalization of Section 3.2 and Section 3.3 (Cases 1, 2, 2.1,
and 2.2) of `Henneberg_arXiv_corrected.tex` (`arXiv:2512.07852v2`):

1. **Complex curve, conformality, and minimality of $\mathcal{H}_{(1,1)}$ (`henneberg11Data`,
   `henneberg11Curve`, `henneberg11Surface`, `isConformalAt2D_henneberg11Surface`,
   `isMinimalAt_henneberg11Surface`)**:
   specialization `m = n = 1` with `f(ω) = 2 (1 - ω⁻⁴)`, `g(ω) = ω`, `h(ω) = λ ω`, agreement
   with `hennebergGeneralCurve 1 1 lam 0`, conformality on `ℂ \ {0}`, and minimality on
   `ℂ \ {0, ±1, ±i}`.
2. **Case 1 (`λ = α + i β ∈ ℂ`, `henneberg11RealParam`, `henneberg11Surface_eq_realParam`,
   `coordProj3`)**:
   explicit real-coordinate parametrization `(x, y, z, w)(u, v)` in `ℝ⁴`, first fundamental form
   formulas for 3D coordinate projections `Y = (x₁, x₂, x₃)` (`coordProj3_firstFundForm`,
   `coordProj3_firstFundForm_of_isConformalAt2D`), and a non-conformality witness at `λ = 1 + i`
   (`not_isConformalAt2D_coordProj3_henneberg11_one_add_I`).
3. **Case 2 (`λ ∈ ℝ`, partial derivatives, invariants `p, q`, and Gram--Schmidt normal frames)**:
   explicit Case 2 (`λ ∈ ℝ`) polynomial realizations `hennebergCase2Xu`, `hennebergCase2Xv` of
   `Re(Φ)` and `-Im(Φ)` wired to `paramTangent2D (henneberg11Surface (λ : ℂ))`, orthogonal
   companions `psi1Vec`, `psi2Vec`, invariant products `p, q`, algebraic Gram--Schmidt orthonormal
   frame `{e₁, e₂, n₁, n₂}` in `ℝ⁴`, general Gram--Schmidt normal projection `normalProj2D` and
   local orthonormal normal frame `gsNormal1`, `gsNormal2` on `henneberg11Surface lam`, and the
   real-`λ` surface formula `henneberg11RealLamParam`.
4. **Cases 2.1 and 2.2 (`λ = 0` vs `λ ∈ ℝ \ {0}` vs `Im(λ) ≠ 0`)**:
   vanishing of the second Gauss map `h(ω) = 0` and embedding of the classical 3D Henneberg
   surface in `ℝ³ × {0}` at `λ = 0`, containment of `henneberg11Surface (λ : ℂ)` inside the
   3-dimensional hyperplane `{w = λ z}` (`henneberg11Surface_real_in_three_dim_subspace`,
   `exists_case22_real_lam_three_dim_witness`, `not_henneberg11Surface_real_spans_R4`), Gauss-map
   injectivity for `λ ∈ ℝ \ {0}`, exact 4D-span characterization (`Im(λ) ≠ 0`), and the induced
   conformal metric factor for both complex and real `λ`.

## Main declarations

- `Papers.arxiv_2512_07852.henneberg11Data`, `henneberg11Data_def`,
  `henneberg11Data_eq_generalData`, `henneberg11Curve`, `henneberg11Curve_def`,
  `henneberg11Curve_eq_generalCurve`, `henneberg11Surface`, `henneberg11Surface_def`,
  `henneberg11Surface_eq_generalSurface`, `isConformalAt2D_henneberg11Surface`,
  `isMinimalAt_henneberg11Surface`.
- `Papers.arxiv_2512_07852.henneberg11RealParam`, `henneberg11RealParam_def`,
  `henneberg11Surface_eq_realParam`, `coordProj3`, `coordProj3_def`, `coordProj3_firstFundForm`,
  `coordProj3_firstFundForm_of_isConformalAt2D`,
  `not_isConformalAt2D_coordProj3_henneberg11_one_add_I`.
- `Papers.arxiv_2512_07852.hennebergCase2Xu`, `hennebergCase2Xv`,
  `hennebergCase2Xu_sub_I_smul_Xv`, `paramTangent2D_henneberg11Surface_real`, `psi1Vec`, `psi2Vec`,
  `invA`, `invB`, `invC`, `invD`, `metricFactorP`, `skewFactorQ`, `case2_inner_invariants`,
  `tangentUnit1`, `tangentUnit2`, `normalVec1`, `normalVec2`, `case2_orthonormal_frame`,
  `henneberg11Surface_real_orthonormal_frame`, `exists_case2_orthonormal_frame_witness`,
  `henneberg11RealLamParam`, `henneberg11Surface_ofReal_eq`, `normalProj2D`, `gsNormal1`,
  `gsNormal2Tilde`, `gsNormal2`, `gramSchmidt_normal_frame_of_isConformalAt2D`,
  `exists_local_gramSchmidt_normal_frame_henneberg11`.
- `Papers.arxiv_2512_07852.henneberg11Data_zero_h`, `henneberg11Surface_zero_three`,
  `henneberg11RealLamParam_three_eq_mul_two`, `henneberg11Surface_real_in_three_dim_subspace`,
  `exists_case22_real_lam_three_dim_witness`, `henneberg11_gaussMaps_injective`,
  `henneberg11Surface_regular_spans_R4_of_im_ne_zero`, `henneberg11Surface_spans_R4_of_im_ne_zero`,
  `henneberg11Surface_regular_spans_R4_iff`, `not_henneberg11Surface_real_spans_R4`,
  `henneberg11_metric_factor`, `henneberg11_real_metric_factor`.

## Source correspondence

- `Henneberg_arXiv_corrected.tex` (`arXiv:2512.07852v2`):
  - Section 3.2: `henneberg11Data`, `henneberg11Curve`,
    `henneberg11Surface`, `isConformalAt2D_henneberg11Surface`, `isMinimalAt_henneberg11Surface`.
  - Section 3.3, Case 1 (`λ ∈ ℂ`, lines 364–420): `henneberg11RealParam`,
    `henneberg11Surface_eq_realParam`, `coordProj3`, `coordProj3_firstFundForm`,
    `coordProj3_firstFundForm_of_isConformalAt2D`,
    `not_isConformalAt2D_coordProj3_henneberg11_one_add_I`.
  - Section 3.3, Case 2 (`λ ∈ ℝ`, lines 423–543): `hennebergCase2Xu`, `hennebergCase2Xv`,
    `paramTangent2D_henneberg11Surface_real`, `psi1Vec`, `psi2Vec`, `invA`, `invB`, `invC`,
    `invD`, `case2_inner_invariants`, `tangentUnit1`, `tangentUnit2`, `normalVec1`, `normalVec2`,
    `case2_orthonormal_frame`, `henneberg11Surface_real_orthonormal_frame`,
    `exists_case2_orthonormal_frame_witness`, `henneberg11RealLamParam`, `normalProj2D`,
    `gsNormal1`, `gsNormal2Tilde`, `gsNormal2`, `gramSchmidt_normal_frame_of_isConformalAt2D`,
    `exists_local_gramSchmidt_normal_frame_henneberg11`.
  - Section 3.3, Cases 2.1 and 2.2 (`λ = 0`, `λ ∈ ℝ \ {0}`, lines 547–565) and metric factors
    (lines 470–486): `henneberg11Data_zero_h`, `henneberg11Surface_zero_three`,
    `henneberg11RealLamParam_three_eq_mul_two`, `henneberg11Surface_real_in_three_dim_subspace`,
    `exists_case22_real_lam_three_dim_witness`, `henneberg11_gaussMaps_injective`,
    `henneberg11Surface_regular_spans_R4_of_im_ne_zero`,
    `henneberg11Surface_spans_R4_of_im_ne_zero`, `henneberg11Surface_regular_spans_R4_iff`,
    `not_henneberg11Surface_real_spans_R4`, `henneberg11_metric_factor`,
    `henneberg11_real_metric_factor`.
-/

public section

open MinimalSurface WithLp
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2512_07852

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-! ### Order-(1,1) Weierstrass data and complex immersion curve -/

section OrderOneOneCurve

/-- Weierstrass data `(f, g, h)` for $\mathcal{H}_{(1,1)}$:
`f(w) = 2 (1 - w⁻⁴)`, `g(w) = w`, `h(w) = λ w`. -/
@[expose, nolint defsWithUnderscore] def henneberg11Data (lam w : ℂ) : ℂ × ℂ × ℂ :=
  (2 * (1 - w ^ (-4 : ℤ)), w, lam * w)

/-- Unfolding identity for `henneberg11Data`. -/
theorem henneberg11Data_def (lam w : ℂ) :
    henneberg11Data lam w = (2 * (1 - w ^ (-4 : ℤ)), w, lam * w) := rfl

/-- On `ℂ \ {0}`, `henneberg11Data lam ω` agrees with `hennebergGeneralData 1 1 lam ω`. -/
theorem henneberg11Data_eq_generalData (lam : ℂ) {w : ℂ} (hω : w ≠ 0) :
    henneberg11Data lam w = hennebergGeneralData 1 1 lam w := by
  rw [hennebergGeneralData_def]
  simp only [henneberg11Data, Nat.cast_one, pow_one, Prod.mk.injEq, and_true]
  have hpow4 : w ^ (2 * 1 + 2 * 1) = w ^ (4 : ℤ) := by
    rw [show 2 * 1 + 2 * 1 = 4 by norm_num, ← zpow_natCast]; rfl
  have hexp : (-1 : ℤ) - 1 - 2 = -4 := by norm_num
  rw [hpow4, hexp]
  calc
    2 * (1 - w ^ (-4 : ℤ)) = 2 - 2 * w ^ (-4 : ℤ) := by ring
    _ = 2 * (w ^ (-4 : ℤ) * (w ^ 4 - 1)) := by
      have h1 : w ^ (-4 : ℤ) * w ^ (4 : ℕ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hω]
        norm_num
      linear_combination -2 * h1
    _ = 2 * w ^ (-4 : ℤ) * (w ^ 4 - 1) := by ring

/-- Complex immersion curve `X(ω)` in `ℂ⁴` for $\mathcal{H}_{(1,1)}$
(`Henneberg_arXiv_corrected.tex`, lines 368–375). -/
@[expose, nolint defsWithUnderscore] def henneberg11Curve (lam w : ℂ) : Fin 4 → ℂ :=
  ![w - (1 + lam ^ 2) / 3 * w ^ 3 + 1 / 3 * w ^ (-3 : ℤ) - (1 + lam ^ 2) * w ^ (-1 : ℤ),
    Complex.I * (w + (1 + lam ^ 2) / 3 * w ^ 3 + 1 / 3 * w ^ (-3 : ℤ) +
      (1 + lam ^ 2) * w ^ (-1 : ℤ)),
    w ^ 2 + w ^ (-2 : ℤ),
    lam * (w ^ 2 + w ^ (-2 : ℤ))]

/-- Unfolding identity for `henneberg11Curve`. -/
theorem henneberg11Curve_def (lam w : ℂ) :
    henneberg11Curve lam w =
      ![w - (1 + lam ^ 2) / 3 * w ^ 3 + 1 / 3 * w ^ (-3 : ℤ) - (1 + lam ^ 2) * w ^ (-1 : ℤ),
        Complex.I * (w + (1 + lam ^ 2) / 3 * w ^ 3 + 1 / 3 * w ^ (-3 : ℤ) +
          (1 + lam ^ 2) * w ^ (-1 : ℤ)),
        w ^ 2 + w ^ (-2 : ℤ),
        lam * (w ^ 2 + w ^ (-2 : ℤ))] := rfl

/-- `henneberg11Curve lam w` coincides identically with `hennebergGeneralCurve 1 1 lam 0 w`. -/
theorem henneberg11Curve_eq_generalCurve (lam w : ℂ) :
    henneberg11Curve lam w = hennebergGeneralCurve 1 1 lam 0 w := by
  rw [hennebergGeneralCurve_def]
  have h1 : w ^ ((1 : ℤ) + 1 - 1) = w := by norm_num
  have h3 : w ^ (3 * (1 : ℤ) + 1 - 1) = w ^ 3 := by norm_num
  have hm1' : w ^ ((1 : ℤ) - 1 - 1) = w ^ (-1 : ℤ) := by norm_num
  have hm3' : w ^ (-((1 : ℤ) + 1 + 1)) = w ^ (-3 : ℤ) := by norm_num
  have h2a : w ^ (2 * (1 : ℤ) + 1 - 1) = w ^ 2 := by norm_num
  have h2b : w ^ ((1 : ℤ) + 2 * 1 - 1) = w ^ 2 := by norm_num
  have hm2 : w ^ (-((1 : ℤ) + 1)) = w ^ (-2 : ℤ) := by norm_num
  ext k; fin_cases k
  · simp only [henneberg11Curve, Pi.zero_apply, Nat.cast_one, add_zero]
    rw [h1, h3, hm3', hm1']; norm_num; ring
  · simp only [henneberg11Curve, Pi.zero_apply, Nat.cast_one, add_zero]
    rw [h1, h3, hm3', hm1']; norm_num; ring
  · simp only [henneberg11Curve, Pi.zero_apply, Nat.cast_one]; rw [h2a, hm2]; norm_num; ring
  · simp only [henneberg11Curve, Pi.zero_apply, Nat.cast_one]; rw [h2b, hm2]; norm_num; ring

/-- The **order-(1,1) Henneberg-type minimal surface** $\mathcal{H}_{(1,1)}$ in `ℝ⁴`. -/
@[expose, nolint defsWithUnderscore] def henneberg11Surface (lam : ℂ) (p : ℝ²) : ℝ⁴ :=
  complexCurveRealPart (henneberg11Curve lam) p

/-- Unfolding identity for `henneberg11Surface`. -/
theorem henneberg11Surface_def (lam : ℂ) (p : ℝ²) :
    henneberg11Surface lam p = complexCurveRealPart (henneberg11Curve lam) p := rfl

/-- `henneberg11Surface lam` agrees identically with `hennebergGeneralSurface 1 1 lam 0`. -/
theorem henneberg11Surface_eq_generalSurface (lam : ℂ) (p : ℝ²) :
    henneberg11Surface lam p = hennebergGeneralSurface 1 1 lam 0 p := by
  rw [hennebergGeneralSurface_def]
  simp only [henneberg11Surface, complexCurveRealPart_def]
  rw [henneberg11Curve_eq_generalCurve lam (r2ToComplex p)]

/-- $\mathcal{H}_{(1,1)}$ is conformal (`MinimalSurface.IsConformalAt2D`) at every point `p` with
`w = u + i v ≠ 0` (`Henneberg_arXiv_corrected.tex`, lines 463–486). -/
theorem isConformalAt2D_henneberg11Surface (lam : ℂ) {p : ℝ²} (hp0 : r2ToComplex p ≠ 0) :
    IsConformalAt2D (henneberg11Surface lam) p := by
  have hsurf : henneberg11Surface lam =
      complexCurveRealPart (hennebergGeneralCurve 1 1 lam 0) :=
    funext fun q ↦ henneberg11Surface_eq_generalSurface lam q
  rw [hsurf]
  exact (isConformalAt2D_complexCurveRealPart_of_null
    (hasDerivAt_hennebergGeneralCurve odd_one odd_one lam 0 hp0)
    (weierstrassFourForm_null _ _ _)).1

/-- $\mathcal{H}_{(1,1)}$ is a conformal minimal immersion (`TauCeti.IsMinimalAt`) at every point
`p` with `w = u + i v ≠ 0` and `w⁴ ≠ 1`. -/
theorem isMinimalAt_henneberg11Surface (lam : ℂ) {p : ℝ²}
    (hp0 : r2ToComplex p ≠ 0) (hp4 : r2ToComplex p ^ 4 ≠ 1) :
    TauCeti.IsMinimalAt (henneberg11Surface lam) p := by
  refine isMinimalAt_weierstrassFour
    (f := fun w ↦ (henneberg11Data lam w).1)
    (g := fun w ↦ (henneberg11Data lam w).2.1)
    (h := fun w ↦ (henneberg11Data lam w).2.2)
    isOpen_compl_singleton hp0 (fun w hω k ↦ ?_) ?_
  · have hfn : (fun z ↦ henneberg11Curve lam z k) =
        fun z ↦ hennebergGeneralCurve 1 1 lam 0 z k :=
      funext fun z ↦ congrFun (henneberg11Curve_eq_generalCurve lam z) k
    have hd := hasDerivAt_hennebergGeneralCurve odd_one odd_one lam 0 hω k
    rw [← henneberg11Data_eq_generalData lam hω] at hd
    rwa [hfn]
  · simp only [henneberg11Data, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
    intro h1
    apply hp4
    have hmul : r2ToComplex p ^ (4 : ℤ) * r2ToComplex p ^ (-4 : ℤ) = r2ToComplex p ^ (4 : ℤ) := by
      rw [← h1, mul_one]
    rw [← zpow_add₀ hp0] at hmul
    norm_num at hmul
    exact hmul.symm

end OrderOneOneCurve

/-! ### Case 1: Real-coordinate parametrization for general `λ = α + i β ∈ ℂ` -/

section CaseOne

/-- Real-coordinate parametrization `(x, y, z, w)(u, v)` of $\mathcal{H}_{(1,1)}$ in `ℝ⁴` for
`λ = α + i β ∈ ℂ` (`Henneberg_arXiv_corrected.tex`, lines 386–410). -/
@[expose, nolint defsWithUnderscore] def henneberg11RealParam (al be u v : ℝ) : ℝ⁴ :=
  let r2 := u ^ 2 + v ^ 2
  let c1 := 1 + al ^ 2 - be ^ 2
  let c2 := 2 * al * be
  WithLp.toLp 2
    ![u - c1 / 3 * (u ^ 3 - 3 * u * v ^ 2) - c1 / r2 * u +
        (u ^ 3 - 3 * u * v ^ 2) / (3 * r2 ^ 3) + c2 / 3 * (3 * u ^ 2 * v - v ^ 3) -
        c2 / r2 * v,
      -v - c1 / 3 * (3 * u ^ 2 * v - v ^ 3) + c1 / r2 * v +
        (3 * u ^ 2 * v - v ^ 3) / (3 * r2 ^ 3) - c2 / 3 * (u ^ 3 - 3 * u * v ^ 2) -
        c2 / r2 * u,
      (u ^ 2 - v ^ 2) * (1 + 1 / r2 ^ 2),
      al * (u ^ 2 - v ^ 2) * (1 + 1 / r2 ^ 2) - 2 * be * u * v * (1 - 1 / r2 ^ 2)]

/-- Unfolding identity for `henneberg11RealParam`. -/
theorem henneberg11RealParam_def (al be u v : ℝ) :
    henneberg11RealParam al be u v =
      let r2 := u ^ 2 + v ^ 2
      let c1 := 1 + al ^ 2 - be ^ 2
      let c2 := 2 * al * be
      WithLp.toLp 2
        ![u - c1 / 3 * (u ^ 3 - 3 * u * v ^ 2) - c1 / r2 * u +
            (u ^ 3 - 3 * u * v ^ 2) / (3 * r2 ^ 3) + c2 / 3 * (3 * u ^ 2 * v - v ^ 3) -
            c2 / r2 * v,
          -v - c1 / 3 * (3 * u ^ 2 * v - v ^ 3) + c1 / r2 * v +
            (3 * u ^ 2 * v - v ^ 3) / (3 * r2 ^ 3) - c2 / 3 * (u ^ 3 - 3 * u * v ^ 2) -
            c2 / r2 * u,
          (u ^ 2 - v ^ 2) * (1 + 1 / r2 ^ 2),
          al * (u ^ 2 - v ^ 2) * (1 + 1 / r2 ^ 2) - 2 * be * u * v * (1 - 1 / r2 ^ 2)] := rfl

private lemma zpow_neg_one_re_im (u v : ℝ) :
    ((⟨u, v⟩ : ℂ) ^ (-1 : ℤ)).re = u / (u ^ 2 + v ^ 2) ∧
      ((⟨u, v⟩ : ℂ) ^ (-1 : ℤ)).im = -v / (u ^ 2 + v ^ 2) := by
  rw [zpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_mk]
  simp [sq, neg_div]

private lemma zpow_neg_two_re_im (u v : ℝ) :
    ((⟨u, v⟩ : ℂ) ^ (-2 : ℤ)).re = (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) ^ 2 ∧
      ((⟨u, v⟩ : ℂ) ^ (-2 : ℤ)).im = -(2 * u * v) / (u ^ 2 + v ^ 2) ^ 2 := by
  have h : (⟨u, v⟩ : ℂ) ^ (-2 : ℤ) = ((⟨u, v⟩ : ℂ) ^ (-1 : ℤ)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  rw [h, sq, Complex.mul_re, Complex.mul_im, (zpow_neg_one_re_im u v).1,
    (zpow_neg_one_re_im u v).2]
  constructor <;> · simp only [div_eq_mul_inv, ← inv_pow]; ring

private lemma zpow_neg_three_re_im (u v : ℝ) :
    ((⟨u, v⟩ : ℂ) ^ (-3 : ℤ)).re = (u ^ 3 - 3 * u * v ^ 2) / (u ^ 2 + v ^ 2) ^ 3 ∧
      ((⟨u, v⟩ : ℂ) ^ (-3 : ℤ)).im = -(3 * u ^ 2 * v - v ^ 3) / (u ^ 2 + v ^ 2) ^ 3 := by
  have h : (⟨u, v⟩ : ℂ) ^ (-3 : ℤ) = (⟨u, v⟩ : ℂ) ^ (-2 : ℤ) * (⟨u, v⟩ : ℂ) ^ (-1 : ℤ) := by
    by_cases h0 : (⟨u, v⟩ : ℂ) = 0
    · simp [h0]
    · rw [← zpow_add₀ h0]; rfl
  rw [h, Complex.mul_re, Complex.mul_im, (zpow_neg_two_re_im u v).1,
    (zpow_neg_two_re_im u v).2, (zpow_neg_one_re_im u v).1, (zpow_neg_one_re_im u v).2]
  have hprod (a b : ℝ) :
      (a / (u ^ 2 + v ^ 2) ^ 2) * (b / (u ^ 2 + v ^ 2)) = (a * b) / (u ^ 2 + v ^ 2) ^ 3 := by
    rw [div_mul_div_comm, ← pow_succ]
  constructor <;> · simp only [hprod]; ring

/-- For all `(u, v) ∈ ℝ²` and `λ = α + i β ∈ ℂ`, `henneberg11Surface ⟨al, be⟩ !₂[u, v]` coincides
with the real-coordinate formula `henneberg11RealParam al be u v`. -/
theorem henneberg11Surface_eq_realParam (al be u v : ℝ) :
    henneberg11Surface ⟨al, be⟩ !₂[u, v] = henneberg11RealParam al be u v := by
  ext k
  have hw : r2ToComplex (!₂[u, v] : ℝ²) = ⟨u, v⟩ := rfl
  have hm1 := zpow_neg_one_re_im u v
  have hm2 := zpow_neg_two_re_im u v
  have hm3 := zpow_neg_three_re_im u v
  simp only [div_eq_mul_inv] at hm1 hm2 hm3
  have hinv3 : (3 * (u ^ 2 + v ^ 2) ^ 3)⁻¹ = (1 / 3 : ℝ) * ((u ^ 2 + v ^ 2)⁻¹) ^ 3 := by
    rw [one_div, mul_inv_rev, inv_pow, mul_comm]
  fin_cases k
  · simp only [henneberg11RealParam, div_eq_mul_inv, hinv3]
    simp [-zpow_neg, pow_succ, pow_zero, henneberg11Surface, complexCurveRealPart_apply,
      hw, henneberg11Curve, hm1.1, hm1.2, hm3.1, hm3.2]
    ring
  · simp only [henneberg11RealParam, div_eq_mul_inv, hinv3]
    simp [-zpow_neg, pow_succ, pow_zero, henneberg11Surface, complexCurveRealPart_apply,
      hw, henneberg11Curve, hm1.1, hm1.2, hm3.1, hm3.2]
    ring
  · simp [-zpow_neg, pow_succ, pow_zero, henneberg11Surface, complexCurveRealPart_apply,
      hw, henneberg11Curve, henneberg11RealParam, hm2.1]
    ring
  · simp [-zpow_neg, pow_succ, pow_zero, henneberg11Surface, complexCurveRealPart_apply,
      hw, henneberg11Curve, henneberg11RealParam, hm2.1, hm2.2]
    ring

private def proj4To3CLM : ℝ⁴ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, x 2]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> rfl
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> rfl }

/-- Orthogonal coordinate projection `Y = (x₁, x₂, x₃)` of a parametrization `X : ℝ² → ℝ⁴`
into `ℝ³` (`Henneberg_arXiv_corrected.tex`, line 419). -/
@[expose, nolint defsWithUnderscore] def coordProj3 (X : ℝ² → ℝ⁴) (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![X p 0, X p 1, X p 2]

/-- Unfolding identity for `coordProj3`. -/
theorem coordProj3_def (X : ℝ² → ℝ⁴) (p : ℝ²) :
    coordProj3 X p = WithLp.toLp 2 ![X p 0, X p 1, X p 2] := rfl

/-- First fundamental form coefficients of the 3D coordinate projection `Y = coordProj3 X`
(`Henneberg_arXiv_corrected.tex`, line 419). -/
theorem coordProj3_firstFundForm {X : ℝ² → ℝ⁴} {p : ℝ²} (hX : DifferentiableAt ℝ X p) :
    ‖paramTangent2D (coordProj3 X) p 0‖ ^ 2 =
        ‖paramTangent2D X p 0‖ ^ 2 - (paramTangent2D X p 0 3) ^ 2 ∧
      ‖paramTangent2D (coordProj3 X) p 1‖ ^ 2 =
        ‖paramTangent2D X p 1‖ ^ 2 - (paramTangent2D X p 1 3) ^ 2 ∧
      ⟪paramTangent2D (coordProj3 X) p 0, paramTangent2D (coordProj3 X) p 1⟫ =
        ⟪paramTangent2D X p 0, paramTangent2D X p 1⟫ -
          paramTangent2D X p 0 3 * paramTangent2D X p 1 3 := by
  have htan (i : Fin 2) :
      paramTangent2D (coordProj3 X) p i = proj4To3CLM (paramTangent2D X p i) := by
    have hcomp : coordProj3 X = ⇑proj4To3CLM ∘ X := rfl
    rw [paramTangent2D_def, paramTangent2D_def, hcomp,
      (proj4To3CLM.hasFDerivAt.comp p hX.hasFDerivAt).fderiv]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [htan 0, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_four]
    simp [proj4To3CLM]
  · rw [htan 1, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_four]
    simp [proj4To3CLM]
  · rw [htan 0, htan 1, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_three, Fin.sum_univ_four]
    simp [proj4To3CLM, RCLike.inner_apply]; ring

/-- When `X` is conformal at `p`, the first fundamental form off-diagonal term of `coordProj3 X`
equals `-(∂₀X(p)₃ * ∂₁X(p)₃)` (`Henneberg_arXiv_corrected.tex`, line 419). -/
theorem coordProj3_firstFundForm_of_isConformalAt2D {X : ℝ² → ℝ⁴} {p : ℝ²}
    (hX : DifferentiableAt ℝ X p) (hconf : IsConformalAt2D X p) :
    ‖paramTangent2D (coordProj3 X) p 0‖ ^ 2 =
        ‖paramTangent2D X p 0‖ ^ 2 - (paramTangent2D X p 0 3) ^ 2 ∧
      ‖paramTangent2D (coordProj3 X) p 1‖ ^ 2 =
        ‖paramTangent2D X p 1‖ ^ 2 - (paramTangent2D X p 1 3) ^ 2 ∧
      ⟪paramTangent2D (coordProj3 X) p 0, paramTangent2D (coordProj3 X) p 1⟫ =
        -(paramTangent2D X p 0 3 * paramTangent2D X p 1 3) := by
  obtain ⟨h0, h1, h01⟩ := coordProj3_firstFundForm hX
  rw [hconf.2, zero_sub] at h01
  exact ⟨h0, h1, h01⟩

/-- Concrete non-conformality witness for 3D coordinate projection (`Henneberg_arXiv_corrected.tex`,
line 419): `coordProj3 (henneberg11Surface (1 + i))` is not conformal at `p = (2, 0)`. -/
theorem not_isConformalAt2D_coordProj3_henneberg11_one_add_I :
    ¬ IsConformalAt2D (coordProj3 (henneberg11Surface (1 + Complex.I))) !₂[2, 0] := by
  have hp_eq : r2ToComplex (!₂[(2 : ℝ), 0] : ℝ²) = (2 : ℂ) := by
    apply Complex.ext <;> simp [r2ToComplex_def]
  have hp0 : r2ToComplex (!₂[(2 : ℝ), 0] : ℝ²) ≠ 0 := by rw [hp_eq]; norm_num
  have hsurf : henneberg11Surface (1 + Complex.I) =
      complexCurveRealPart (hennebergGeneralCurve 1 1 (1 + Complex.I) 0) :=
    funext fun q ↦ henneberg11Surface_eq_generalSurface (1 + Complex.I) q
  have hderiv : ∀ w ∈ ({0}ᶜ : Set ℂ), ∀ k : Fin 4,
      HasDerivAt (fun z ↦ hennebergGeneralCurve 1 1 (1 + Complex.I) 0 z k)
        (weierstrassFourForm (2 * (1 - w ^ (-4 : ℤ))) w ((1 + Complex.I) * w) k) w := by
    intro w hw k
    have hd := hasDerivAt_hennebergGeneralCurve odd_one odd_one (1 + Complex.I) 0 hw k
    rwa [← henneberg11Data_eq_generalData (1 + Complex.I) hw] at hd
  have hdiff : DifferentiableAt ℝ (henneberg11Surface (1 + Complex.I)) !₂[2, 0] := by
    rw [hsurf]
    exact (contDiffAt_and_isHarmonicAt2D_complexCurveRealPart
      isOpen_compl_singleton hp0 hderiv).1.differentiableAt (by simp)
  have hconf := isConformalAt2D_henneberg11Surface (1 + Complex.I) hp0
  obtain ⟨ht0, ht1⟩ := paramTangent2D_complexCurveRealPart (hderiv _ hp0)
  rw [← hsurf] at ht0 ht1
  have hx0 : paramTangent2D (henneberg11Surface (1 + Complex.I)) !₂[2, 0] 0 3 = 15 / 4 := by
    rw [ht0, hp_eq]; simp [weierstrassFourForm_apply_three]; norm_num
  have hx1 : paramTangent2D (henneberg11Surface (1 + Complex.I)) !₂[2, 0] 1 3 = -(15 / 4) := by
    rw [ht1, hp_eq]; simp [weierstrassFourForm_apply_three]; norm_num
  intro hproj
  have h01 := (coordProj3_firstFundForm_of_isConformalAt2D hdiff hconf).2.2
  rw [hproj.2, hx0, hx1] at h01
  norm_num at h01

end CaseOne

/-! ### Case 2: Partial derivatives, invariants `p, q`, and Gram--Schmidt normal frame (`λ ∈ ℝ`) -/

section CaseTwo

/-- Explicit Case 2 (`λ ∈ ℝ`) polynomial realization of `Re(Φ)` for `f(ω) = 2 (1 - ω⁻⁴)`,
`g = g₁ + i g₂`, and `h = λ (h₁ + i h₂)` (`Henneberg_arXiv_corrected.tex`, lines 439–454). -/
@[expose, nolint defsWithUnderscore] def hennebergCase2Xu (u v g₁ g₂ h₁ h₂ lam : ℝ) : ℝ⁴ :=
  let r8 := (u ^ 2 + v ^ 2) ^ 4
  let r0 := g₁ ^ 2 - g₂ ^ 2 + lam ^ 2 * h₁ ^ 2 - lam ^ 2 * h₂ ^ 2
  let i0 := 2 * (g₁ * g₂ + lam ^ 2 * h₁ * h₂)
  let p4 := u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4
  let q4 := 4 * u ^ 3 * v - 4 * u * v ^ 3
  let a0 := 1 - p4 / r8
  let b0 := q4 / r8
  WithLp.toLp 2
    ![a0 * (1 - r0) + b0 * i0,
      -a0 * i0 - b0 * (1 + r0),
      2 * g₁ - 2 / r8 * (p4 * g₁ + q4 * g₂),
      2 * lam * h₁ - 2 * lam / r8 * (p4 * h₁ + q4 * h₂)]

/-- Unfolding identity for `hennebergCase2Xu`. -/
theorem hennebergCase2Xu_def (u v g₁ g₂ h₁ h₂ lam : ℝ) :
    hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam =
      let r8 := (u ^ 2 + v ^ 2) ^ 4
      let r0 := g₁ ^ 2 - g₂ ^ 2 + lam ^ 2 * h₁ ^ 2 - lam ^ 2 * h₂ ^ 2
      let i0 := 2 * (g₁ * g₂ + lam ^ 2 * h₁ * h₂)
      let p4 := u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4
      let q4 := 4 * u ^ 3 * v - 4 * u * v ^ 3
      let a0 := 1 - p4 / r8
      let b0 := q4 / r8
      WithLp.toLp 2
        ![a0 * (1 - r0) + b0 * i0,
          -a0 * i0 - b0 * (1 + r0),
          2 * g₁ - 2 / r8 * (p4 * g₁ + q4 * g₂),
          2 * lam * h₁ - 2 * lam / r8 * (p4 * h₁ + q4 * h₂)] := rfl

/-- Explicit Case 2 (`λ ∈ ℝ`) polynomial realization of `-Im(Φ)` for `f(ω) = 2 (1 - ω⁻⁴)`,
`g = g₁ + i g₂`, and `h = λ (h₁ + i h₂)` (`Henneberg_arXiv_corrected.tex`, lines 439–454). -/
@[expose, nolint defsWithUnderscore] def hennebergCase2Xv (u v g₁ g₂ h₁ h₂ lam : ℝ) : ℝ⁴ :=
  let r8 := (u ^ 2 + v ^ 2) ^ 4
  let r0 := g₁ ^ 2 - g₂ ^ 2 + lam ^ 2 * h₁ ^ 2 - lam ^ 2 * h₂ ^ 2
  let i0 := 2 * (g₁ * g₂ + lam ^ 2 * h₁ * h₂)
  let p4 := u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4
  let q4 := 4 * u ^ 3 * v - 4 * u * v ^ 3
  let a0 := 1 - p4 / r8
  let b0 := q4 / r8
  WithLp.toLp 2
    ![a0 * i0 - b0 * (1 - r0),
      -a0 * (1 + r0) + b0 * i0,
      -2 * g₂ + 2 / r8 * (p4 * g₂ - q4 * g₁),
      -2 * lam * h₂ + 2 * lam / r8 * (p4 * h₂ - q4 * h₁)]

/-- Unfolding identity for `hennebergCase2Xv`. -/
theorem hennebergCase2Xv_def (u v g₁ g₂ h₁ h₂ lam : ℝ) :
    hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam =
      let r8 := (u ^ 2 + v ^ 2) ^ 4
      let r0 := g₁ ^ 2 - g₂ ^ 2 + lam ^ 2 * h₁ ^ 2 - lam ^ 2 * h₂ ^ 2
      let i0 := 2 * (g₁ * g₂ + lam ^ 2 * h₁ * h₂)
      let p4 := u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4
      let q4 := 4 * u ^ 3 * v - 4 * u * v ^ 3
      let a0 := 1 - p4 / r8
      let b0 := q4 / r8
      WithLp.toLp 2
        ![a0 * i0 - b0 * (1 - r0),
          -a0 * (1 + r0) + b0 * i0,
          -2 * g₂ + 2 / r8 * (p4 * g₂ - q4 * g₁),
          -2 * lam * h₂ + 2 * lam / r8 * (p4 * h₂ - q4 * h₁)] := rfl

private lemma zpow_neg_four_re_im (u v : ℝ) :
    ((⟨u, v⟩ : ℂ) ^ (-4 : ℤ)).re = (u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4) / (u ^ 2 + v ^ 2) ^ 4 ∧
      ((⟨u, v⟩ : ℂ) ^ (-4 : ℤ)).im =
        -(4 * u ^ 3 * v - 4 * u * v ^ 3) / (u ^ 2 + v ^ 2) ^ 4 := by
  have h : (⟨u, v⟩ : ℂ) ^ (-4 : ℤ) = ((⟨u, v⟩ : ℂ) ^ (-2 : ℤ)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  rw [h, sq, Complex.mul_re, Complex.mul_im, (zpow_neg_two_re_im u v).1,
    (zpow_neg_two_re_im u v).2]
  constructor <;> · simp only [div_eq_mul_inv, ← inv_pow]; ring

/-- Exact Cauchy--Riemann identity `X_u - i X_v = Φ(ω)` for `hennebergCase2Xu` and
`hennebergCase2Xv`. -/
theorem hennebergCase2Xu_sub_I_smul_Xv (u v g₁ g₂ h₁ h₂ lam : ℝ) (k : Fin 4) :
    (hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam k : ℂ) -
      Complex.I * (hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam k : ℂ) =
      weierstrassFourForm (2 * (1 - (⟨u, v⟩ : ℂ) ^ (-4 : ℤ))) ⟨g₁, g₂⟩
        ((lam : ℂ) * ⟨h₁, h₂⟩) k := by
  have hm4 := zpow_neg_four_re_im u v
  rw [weierstrassFourForm_def]
  apply Complex.ext <;> fin_cases k <;>
    · simp [-zpow_neg, -Complex.ofReal_pow, -Complex.ofReal_add, -Complex.ofReal_mul,
        -Complex.ofReal_inv, -Complex.ofReal_sub,
        hennebergCase2Xu, hennebergCase2Xv, sq, hm4.1, hm4.2]
      ring

/-- For real `lam : ℝ` and `(u, v) ≠ (0, 0)`, the actual coordinate partial derivatives
`paramTangent2D (henneberg11Surface (lam : ℂ)) !₂[u, v]` coincide with `hennebergCase2Xu` and
`hennebergCase2Xv` evaluated at `(g₁, g₂) = (u, v)` and `(h₁, h₂) = (u, v)`. -/
theorem paramTangent2D_henneberg11Surface_real (lam : ℝ) {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≠ 0) :
    paramTangent2D (henneberg11Surface (lam : ℂ)) !₂[u, v] 0 =
        hennebergCase2Xu u v u v u v lam ∧
      paramTangent2D (henneberg11Surface (lam : ℂ)) !₂[u, v] 1 =
        hennebergCase2Xv u v u v u v lam := by
  have hp0 : r2ToComplex (!₂[u, v] : ℝ²) ≠ 0 := fun h0 ↦ huv <| by
    have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
    rw [r2ToComplex_def] at hre him; simp at hre him; simp [hre, him]
  have hsurf : henneberg11Surface (lam : ℂ) =
      complexCurveRealPart (hennebergGeneralCurve 1 1 (lam : ℂ) 0) :=
    funext fun q ↦ henneberg11Surface_eq_generalSurface (lam : ℂ) q
  have hderiv : ∀ k : Fin 4,
      HasDerivAt (fun z ↦ hennebergGeneralCurve 1 1 (lam : ℂ) 0 z k)
        (weierstrassFourForm (2 * (1 - (⟨u, v⟩ : ℂ) ^ (-4 : ℤ))) ⟨u, v⟩
          ((lam : ℂ) * ⟨u, v⟩) k) (r2ToComplex (!₂[u, v] : ℝ²)) := fun k ↦ by
    have hd := hasDerivAt_hennebergGeneralCurve odd_one odd_one (lam : ℂ) 0 hp0 k
    rwa [← henneberg11Data_eq_generalData (lam : ℂ) hp0] at hd
  obtain ⟨ht0, ht1⟩ := paramTangent2D_complexCurveRealPart hderiv
  rw [hsurf]
  refine ⟨?_, ?_⟩
  · rw [ht0]; ext k
    have hcr := congrArg Complex.re (hennebergCase2Xu_sub_I_smul_Xv u v u v u v lam k)
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      zero_sub, Complex.ofReal_re, Complex.ofReal_im] at hcr
    simpa [WithLp.ofLp_toLp] using hcr.symm
  · rw [ht1]; ext k
    have hci := congrArg Complex.im (hennebergCase2Xu_sub_I_smul_Xv u v u v u v lam k)
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_add, Complex.ofReal_re, Complex.ofReal_im] at hci
    change -(weierstrassFourForm (2 * (1 - (⟨u, v⟩ : ℂ) ^ (-4 : ℤ))) ⟨u, v⟩
        ((lam : ℂ) * ⟨u, v⟩) k).im = (hennebergCase2Xv u v u v u v lam).ofLp k
    linarith

/-- Orthogonal companion vector `ψ₁ = (-X_{u₂}, X_{u₁}, -X_{u₄}, X_{u₃})` in `ℝ⁴`. -/
@[nolint defsWithUnderscore] def psi1Vec (Xu : ℝ⁴) : ℝ⁴ :=
  WithLp.toLp 2 ![-Xu 1, Xu 0, -Xu 3, Xu 2]

/-- Orthogonal companion vector `ψ₂ = (-X_{v₂}, X_{v₁}, -X_{v₄}, X_{v₃})` in `ℝ⁴`. -/
@[nolint defsWithUnderscore] def psi2Vec (Xv : ℝ⁴) : ℝ⁴ :=
  WithLp.toLp 2 ![-Xv 1, Xv 0, -Xv 3, Xv 2]

/-- `ψ₁` is orthogonal to `X_u`. -/
theorem inner_psi1Vec_self (Xu : ℝ⁴) : ⟪Xu, psi1Vec Xu⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [psi1Vec, RCLike.inner_apply]; ring

/-- `ψ₂` is orthogonal to `X_v`. -/
theorem inner_psi2Vec_self (Xv : ℝ⁴) : ⟪Xv, psi2Vec Xv⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [psi2Vec, RCLike.inner_apply]; ring

/-- Case 2 polynomial invariant `𝔄 = (u² + v²)⁴ - 2 (u² + v²)² + 16 u² v²`. -/
@[nolint defsWithUnderscore] def invA (u v : ℝ) : ℝ :=
  (u ^ 2 + v ^ 2) ^ 4 - 2 * (u ^ 2 + v ^ 2) ^ 2 + 16 * u ^ 2 * v ^ 2

/-- Case 2 invariant `𝔅 = (-g₁ + λ h₂)² + (g₂ + λ h₁)²`. -/
@[nolint defsWithUnderscore] def invB (g₁ g₂ h₁ h₂ lam : ℝ) : ℝ :=
  (-g₁ + lam * h₂) ^ 2 + (g₂ + lam * h₁) ^ 2

/-- Case 2 invariant `ℭ = (g₁ + λ h₂)² + (-g₂ + λ h₁)²`. -/
@[nolint defsWithUnderscore] def invC (g₁ g₂ h₁ h₂ lam : ℝ) : ℝ :=
  (g₁ + lam * h₂) ^ 2 + (-g₂ + lam * h₁) ^ 2

/-- Case 2 radial invariant `𝔇 = (u² + v²)⁻⁴`. -/
@[nolint defsWithUnderscore] def invD (u v : ℝ) : ℝ :=
  ((u ^ 2 + v ^ 2) ^ 4)⁻¹

/-- Case 2 conformal metric factor `p = (𝔄 + 1)(𝔅 + 1)(ℭ + 1)𝔇` realizing `E`
(`Henneberg_arXiv_corrected.tex`, line 470). -/
@[nolint defsWithUnderscore] def metricFactorP (u v g₁ g₂ h₁ h₂ lam : ℝ) : ℝ :=
  (invA u v + 1) * (invB g₁ g₂ h₁ h₂ lam + 1) * (invC g₁ g₂ h₁ h₂ lam + 1) * invD u v

/-- Case 2 skew inner-product invariant `q = (𝔄 + 1)(-𝔅 + 1)(ℭ + 1)𝔇`. -/
@[nolint defsWithUnderscore] def skewFactorQ (u v g₁ g₂ h₁ h₂ lam : ℝ) : ℝ :=
  (invA u v + 1) * (-invB g₁ g₂ h₁ h₂ lam + 1) * (invC g₁ g₂ h₁ h₂ lam + 1) * invD u v

/-- Exact polynomial factorization of all inner products among `X_u, X_v, ψ₁, ψ₂` in Case 2
(`λ ∈ ℝ`) in terms of `p` and `q`. -/
theorem case2_inner_invariants {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≠ 0) (g₁ g₂ h₁ h₂ lam : ℝ) :
    let Xu := hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam
    let Xv := hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam
    let ψ₁ := psi1Vec Xu
    let ψ₂ := psi2Vec Xv
    let p := metricFactorP u v g₁ g₂ h₁ h₂ lam
    let q := skewFactorQ u v g₁ g₂ h₁ h₂ lam
    ⟪Xu, Xu⟫ = p ∧ ⟪Xv, Xv⟫ = p ∧ ⟪Xu, Xv⟫ = 0 ∧
      ⟪ψ₁, ψ₁⟫ = p ∧ ⟪ψ₂, ψ₂⟫ = p ∧ ⟪Xu, ψ₂⟫ = q ∧ ⟪Xv, ψ₁⟫ = -q := by
  dsimp only
  have hr8 : (u ^ 2 + v ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 huv
  have hinv : ((u ^ 2 + v ^ 2) ^ 4)⁻¹ * (u ^ 2 + v ^ 2) ^ 4 = 1 := inv_mul_cancel₀ hr8
  have hinv2 : (((u ^ 2 + v ^ 2) ^ 4)⁻¹) ^ 2 * ((u ^ 2 + v ^ 2) ^ 4) ^ 2 = 1 := by
    rw [← mul_pow, hinv, one_pow]
  have hinv12 : ((u ^ 2 + v ^ 2) ^ 4)⁻¹ * ((u ^ 2 + v ^ 2) ^ 4) ^ 2 = (u ^ 2 + v ^ 2) ^ 4 := by
    calc ((u ^ 2 + v ^ 2) ^ 4)⁻¹ * ((u ^ 2 + v ^ 2) ^ 4) ^ 2 =
        (((u ^ 2 + v ^ 2) ^ 4)⁻¹ * (u ^ 2 + v ^ 2) ^ 4) * (u ^ 2 + v ^ 2) ^ 4 := by ring
      _ = (u ^ 2 + v ^ 2) ^ 4 := by rw [hinv, one_mul]
  have h1 : ⟪hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam,
      hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam⟫ = metricFactorP u v g₁ g₂ h₁ h₂ lam := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hr8)
    simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
      hennebergCase2Xu, metricFactorP, invA, invB, invC, invD, div_eq_mul_inv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set R := (u ^ 2 + v ^ 2) ^ 4
    have hR22 : R ^ 2 * R⁻¹ ^ 2 = 1 := by rw [mul_comm]; exact hinv2
    have hR21 : R ^ 2 * R⁻¹ = R := by rw [mul_comm]; exact hinv12
    have hR31 : R ^ 3 * R⁻¹ = R ^ 2 := by
      rw [show R ^ 3 * R⁻¹ = R * (R ^ 2 * R⁻¹) by ring, hR21]; ring
    ring_nf; simp only [mul_assoc, hR22, hR21, hR31]; dsimp only [R]; ring
  have h2 : ⟪hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam,
      hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam⟫ = metricFactorP u v g₁ g₂ h₁ h₂ lam := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hr8)
    simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
      hennebergCase2Xv, metricFactorP, invA, invB, invC, invD, div_eq_mul_inv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set R := (u ^ 2 + v ^ 2) ^ 4
    have hR22 : R ^ 2 * R⁻¹ ^ 2 = 1 := by rw [mul_comm]; exact hinv2
    have hR21 : R ^ 2 * R⁻¹ = R := by rw [mul_comm]; exact hinv12
    have hR31 : R ^ 3 * R⁻¹ = R ^ 2 := by
      rw [show R ^ 3 * R⁻¹ = R * (R ^ 2 * R⁻¹) by ring, hR21]; ring
    ring_nf; simp only [mul_assoc, hR22, hR21, hR31]; dsimp only [R]; ring
  have h3 : ⟪hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam,
      hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam⟫ = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hr8)
    simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
      hennebergCase2Xu, hennebergCase2Xv, div_eq_mul_inv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul]
    set R := (u ^ 2 + v ^ 2) ^ 4; ring_nf
  have h4 : ⟪psi1Vec (hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam),
      psi1Vec (hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam)⟫ =
      metricFactorP u v g₁ g₂ h₁ h₂ lam := by
    rw [← h1, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [psi1Vec, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have h5 : ⟪psi2Vec (hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam),
      psi2Vec (hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam)⟫ =
      metricFactorP u v g₁ g₂ h₁ h₂ lam := by
    rw [← h2, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [psi2Vec, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have h6 : ⟪hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam,
      psi2Vec (hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam)⟫ = skewFactorQ u v g₁ g₂ h₁ h₂ lam := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hr8)
    simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
      hennebergCase2Xu, hennebergCase2Xv, psi2Vec, skewFactorQ, invA, invB, invC, invD,
      div_eq_mul_inv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set R := (u ^ 2 + v ^ 2) ^ 4
    have hR22 : R ^ 2 * R⁻¹ ^ 2 = 1 := by rw [mul_comm]; exact hinv2
    have hR21 : R ^ 2 * R⁻¹ = R := by rw [mul_comm]; exact hinv12
    have hR31 : R ^ 3 * R⁻¹ = R ^ 2 := by
      rw [show R ^ 3 * R⁻¹ = R * (R ^ 2 * R⁻¹) by ring, hR21]; ring
    ring_nf; simp only [mul_assoc, hR22, hR21, hR31]; dsimp only [R]; ring
  have h7 : ⟪hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam,
      psi1Vec (hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam)⟫ = -skewFactorQ u v g₁ g₂ h₁ h₂ lam := by
    have hsym : ⟪hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam,
        psi1Vec (hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam)⟫ =
        -⟪hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam,
          psi2Vec (hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam)⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [psi1Vec, psi2Vec, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hsym, h6]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Case 2 unit tangent vector `e₁ = p⁻¹ᐟ² X_u` (`Henneberg_arXiv_corrected.tex`, line 496). -/
@[nolint defsWithUnderscore] def tangentUnit1 (u v g₁ g₂ h₁ h₂ lam : ℝ) : ℝ⁴ :=
  (Real.sqrt (metricFactorP u v g₁ g₂ h₁ h₂ lam))⁻¹ • hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam

/-- Case 2 unit tangent vector `e₂ = p⁻¹ᐟ² X_v` (`Henneberg_arXiv_corrected.tex`, line 497). -/
@[nolint defsWithUnderscore] def tangentUnit2 (u v g₁ g₂ h₁ h₂ lam : ℝ) : ℝ⁴ :=
  (Real.sqrt (metricFactorP u v g₁ g₂ h₁ h₂ lam))⁻¹ • hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam

/-- Explicit Case 2 algebraic Gram--Schmidt first unit normal vector `n₁` in `ℝ⁴`. -/
@[nolint defsWithUnderscore] def normalVec1 (u v g₁ g₂ h₁ h₂ lam : ℝ) : ℝ⁴ :=
  let A := invA u v
  let B := invB g₁ g₂ h₁ h₂ lam
  let C := invC g₁ g₂ h₁ h₂ lam
  let D := invD u v
  let c := Real.sqrt ((B + 1) / (4 * (A + 1) * B * (C + 1) * D))
  c • (((-B + 1) / (B + 1)) • hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam +
    psi1Vec (hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam))

/-- Explicit Case 2 algebraic Gram--Schmidt second unit normal vector `n₂` in `ℝ⁴`. -/
@[nolint defsWithUnderscore] def normalVec2 (u v g₁ g₂ h₁ h₂ lam : ℝ) : ℝ⁴ :=
  let A := invA u v
  let B := invB g₁ g₂ h₁ h₂ lam
  let C := invC g₁ g₂ h₁ h₂ lam
  let D := invD u v
  let c := Real.sqrt ((B + 1) / (4 * (A + 1) * B * (C + 1) * D))
  c • (((B - 1) / (B + 1)) • hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam +
    psi2Vec (hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam))

private lemma psi1_inner_psi2_eq (Xu Xv : ℝ⁴) :
    ⟪psi1Vec Xu, psi2Vec Xv⟫ = ⟪Xu, Xv⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  simp [psi1Vec, psi2Vec, RCLike.inner_apply]; ring

/-- **Orthonormal tangent and normal frame `{e₁, e₂, n₁, n₂}` in `ℝ⁴`.**
Whenever `(u, v) ≠ (0, 0)`, `𝔄 + 1 > 0`, and `𝔅 > 0`, the vectors `e₁, e₂, n₁, n₂` form an
orthonormal frame in `ℝ⁴`. -/
theorem case2_orthonormal_frame {u v g₁ g₂ h₁ h₂ lam : ℝ}
    (huv : u ^ 2 + v ^ 2 ≠ 0) (hA : 0 < invA u v + 1) (hB : 0 < invB g₁ g₂ h₁ h₂ lam) :
    let e₁ := tangentUnit1 u v g₁ g₂ h₁ h₂ lam
    let e₂ := tangentUnit2 u v g₁ g₂ h₁ h₂ lam
    let n₁ := normalVec1 u v g₁ g₂ h₁ h₂ lam
    let n₂ := normalVec2 u v g₁ g₂ h₁ h₂ lam
    ⟪e₁, e₁⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      ⟪n₁, n₁⟫ = 1 ∧ ⟪n₂, n₂⟫ = 1 ∧ ⟪n₁, n₂⟫ = 0 ∧
      ⟪n₁, e₁⟫ = 0 ∧ ⟪n₁, e₂⟫ = 0 ∧ ⟪n₂, e₁⟫ = 0 ∧ ⟪n₂, e₂⟫ = 0 := by
  dsimp only
  set Xu := hennebergCase2Xu u v g₁ g₂ h₁ h₂ lam
  set Xv := hennebergCase2Xv u v g₁ g₂ h₁ h₂ lam
  set ψ₁ := psi1Vec Xu
  set ψ₂ := psi2Vec Xv
  set A := invA u v
  set B := invB g₁ g₂ h₁ h₂ lam
  set C := invC g₁ g₂ h₁ h₂ lam
  set D := invD u v
  set p := metricFactorP u v g₁ g₂ h₁ h₂ lam
  set q := skewFactorQ u v g₁ g₂ h₁ h₂ lam
  have hC : 0 < C + 1 := by
    have : 0 ≤ C := add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hD : 0 < D := inv_pos.mpr (pow_pos (by
    rcases ne_iff_lt_or_gt.mp huv with hlt | hgt
    · linarith [sq_nonneg u, sq_nonneg v]
    · exact hgt) 4)
  have hp_pos : 0 < p := mul_pos (mul_pos (mul_pos hA (by linarith)) hC) hD
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hB1_ne : B + 1 ≠ 0 := by linarith
  have hdenom_pos : 0 < 4 * (A + 1) * B * (C + 1) * D := by positivity
  have hdenom_ne : 4 * (A + 1) * B * (C + 1) * D ≠ 0 := hdenom_pos.ne'
  have hcoef_nonneg : 0 ≤ (B + 1) / (4 * (A + 1) * B * (C + 1) * D) :=
    div_nonneg (by linarith) hdenom_pos.le
  obtain ⟨hXuXu, hXvXv, hXuXv, hψ₁ψ₁, hψ₂ψ₂, hXuψ₂, hXvψ₁⟩ :=
    case2_inner_invariants huv g₁ g₂ h₁ h₂ lam
  have hψ₁Xu : ⟪ψ₁, Xu⟫ = 0 := by rw [real_inner_comm]; exact inner_psi1Vec_self Xu
  have hψ₂Xv : ⟪ψ₂, Xv⟫ = 0 := by rw [real_inner_comm]; exact inner_psi2Vec_self Xv
  have hψ₁ψ₂ : ⟪ψ₁, ψ₂⟫ = 0 := by rw [psi1_inner_psi2_eq, hXuXv]
  have hXvXu : ⟪Xv, Xu⟫ = 0 := by rw [real_inner_comm, hXuXv]
  have hψ₂Xu : ⟪ψ₂, Xu⟫ = q := by rw [real_inner_comm, hXuψ₂]
  have hψ₁Xv : ⟪ψ₁, Xv⟫ = -q := by rw [real_inner_comm, hXvψ₁]
  have hsq_p : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
  set c := Real.sqrt ((B + 1) / (4 * (A + 1) * B * (C + 1) * D))
  have hc_sq : c ^ 2 = (B + 1) / (4 * (A + 1) * B * (C + 1) * D) := Real.sq_sqrt hcoef_nonneg
  have he1e1 : ⟪tangentUnit1 u v g₁ g₂ h₁ h₂ lam, tangentUnit1 u v g₁ g₂ h₁ h₂ lam⟫ = 1 := by
    simp only [tangentUnit1, real_inner_smul_left, real_inner_smul_right, hXuXu]
    calc
      (Real.sqrt p)⁻¹ * ((Real.sqrt p)⁻¹ * p) = p / (Real.sqrt p ^ 2) := by ring
      _ = 1 := by rw [hsq_p, div_self hp_ne]
  have he2e2 : ⟪tangentUnit2 u v g₁ g₂ h₁ h₂ lam, tangentUnit2 u v g₁ g₂ h₁ h₂ lam⟫ = 1 := by
    simp only [tangentUnit2, real_inner_smul_left, real_inner_smul_right, hXvXv]
    calc
      (Real.sqrt p)⁻¹ * ((Real.sqrt p)⁻¹ * p) = p / (Real.sqrt p ^ 2) := by ring
      _ = 1 := by rw [hsq_p, div_self hp_ne]
  have he1e2 : ⟪tangentUnit1 u v g₁ g₂ h₁ h₂ lam, tangentUnit2 u v g₁ g₂ h₁ h₂ lam⟫ = 0 := by
    simp [tangentUnit1, tangentUnit2, real_inner_smul_left, real_inner_smul_right, hXuXv]
  have hn1_Xu : ⟪normalVec1 u v g₁ g₂ h₁ h₂ lam, Xu⟫ = 0 := by
    simp only [normalVec1, inner_add_left, real_inner_smul_left]
    rw [hXvXu, hψ₁Xu]; ring
  have hn1_Xv : ⟪normalVec1 u v g₁ g₂ h₁ h₂ lam, Xv⟫ = 0 := by
    simp only [normalVec1, inner_add_left, real_inner_smul_left]
    rw [hXvXv, hψ₁Xv]
    have hpq : ((-B + 1) / (B + 1)) * p + -q = 0 := by
      dsimp only [p, q, metricFactorP, skewFactorQ]
      field_simp [hB1_ne]; ring
    rw [hpq, mul_zero]
  have hn2_Xu : ⟪normalVec2 u v g₁ g₂ h₁ h₂ lam, Xu⟫ = 0 := by
    simp only [normalVec2, inner_add_left, real_inner_smul_left]
    rw [hXuXu, hψ₂Xu]
    have hpq : ((B - 1) / (B + 1)) * p + q = 0 := by
      dsimp only [p, q, metricFactorP, skewFactorQ]
      field_simp [hB1_ne]; ring
    rw [hpq, mul_zero]
  have hn2_Xv : ⟪normalVec2 u v g₁ g₂ h₁ h₂ lam, Xv⟫ = 0 := by
    simp only [normalVec2, inner_add_left, real_inner_smul_left]
    rw [hXuXv, hψ₂Xv]; ring
  have hn1n1 : ⟪normalVec1 u v g₁ g₂ h₁ h₂ lam, normalVec1 u v g₁ g₂ h₁ h₂ lam⟫ = 1 := by
    simp only [normalVec1, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [hXvXv, hXvψ₁, hψ₁Xv, hψ₁ψ₁]
    change c * (((-B + 1) / (B + 1)) * (c * (((-B + 1) / (B + 1)) * p + -q)) +
      c * (((-B + 1) / (B + 1)) * -q + p)) = 1
    ring_nf; rw [hc_sq]; dsimp only [p, q, metricFactorP, skewFactorQ]
    field_simp [hB1_ne, hdenom_ne]; ring
  have hn2n2 : ⟪normalVec2 u v g₁ g₂ h₁ h₂ lam, normalVec2 u v g₁ g₂ h₁ h₂ lam⟫ = 1 := by
    simp only [normalVec2, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [hXuXu, hXuψ₂, hψ₂Xu, hψ₂ψ₂]
    change c * (((B - 1) / (B + 1)) * (c * (((B - 1) / (B + 1)) * p + q)) +
      c * (((B - 1) / (B + 1)) * q + p)) = 1
    ring_nf; rw [hc_sq]; dsimp only [p, q, metricFactorP, skewFactorQ]
    field_simp [hB1_ne, hdenom_ne]; ring
  have hn1n2 : ⟪normalVec1 u v g₁ g₂ h₁ h₂ lam, normalVec2 u v g₁ g₂ h₁ h₂ lam⟫ = 0 := by
    simp only [normalVec1, normalVec2, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [hXvXu, inner_psi2Vec_self Xv, hψ₁Xu, hψ₁ψ₂]; ring
  refine ⟨he1e1, he2e2, he1e2, hn1n1, hn2n2, hn1n2, ?_, ?_, ?_, ?_⟩
  · simp only [tangentUnit1, real_inner_smul_right]; exact mul_eq_zero_of_right _ hn1_Xu
  · simp only [tangentUnit2, real_inner_smul_right]; exact mul_eq_zero_of_right _ hn1_Xv
  · simp only [tangentUnit1, real_inner_smul_right]; exact mul_eq_zero_of_right _ hn2_Xu
  · simp only [tangentUnit2, real_inner_smul_right]; exact mul_eq_zero_of_right _ hn2_Xv

/-- `𝔄(u, v) + 1` equals `((u² + v²)² - 1)² + (4uv)²`. -/
theorem invA_add_one_eq_normSq (u v : ℝ) :
    invA u v + 1 = ((u ^ 2 + v ^ 2) ^ 2 - 1) ^ 2 + (4 * u * v) ^ 2 := by
  simp only [invA]; ring

/-- Away from the four branch points `ω⁴ = 1`, `𝔄(u, v) + 1 > 0`. -/
theorem invA_add_one_pos_of_pow_four_ne_one {u v : ℝ} (h4 : (⟨u, v⟩ : ℂ) ^ 4 ≠ 1) :
    0 < invA u v + 1 := by
  rw [invA_add_one_eq_normSq]
  have hnonneg : 0 ≤ ((u ^ 2 + v ^ 2) ^ 2 - 1) ^ 2 + (4 * u * v) ^ 2 := by positivity
  refine lt_of_le_of_ne hnonneg (fun h0 ↦ h4 ?_)
  have h1 : (u ^ 2 + v ^ 2) ^ 2 - 1 = 0 := by
    nlinarith [sq_nonneg ((u ^ 2 + v ^ 2) ^ 2 - 1), sq_nonneg (4 * u * v)]
  have h2 : 4 * u * v = 0 := by
    nlinarith [sq_nonneg ((u ^ 2 + v ^ 2) ^ 2 - 1), sq_nonneg (4 * u * v)]
  apply Complex.ext
  · have hre : ((⟨u, v⟩ : ℂ) ^ 4).re = (u ^ 2 + v ^ 2) ^ 2 - 8 * u ^ 2 * v ^ 2 := by
      simp [pow_succ]; ring
    rw [hre, Complex.one_re]; nlinarith
  · have him : ((⟨u, v⟩ : ℂ) ^ 4).im = 4 * u * v * (u ^ 2 - v ^ 2) := by
      simp [pow_succ]; ring
    rw [him, h2, zero_mul, Complex.one_im]

/-- At `(g₁, g₂) = (u, v)` and `(h₁, h₂) = (u, v)`, `𝔅 = (1 + λ²)(u² + v²)`. -/
theorem invB_self_eq (u v lam : ℝ) :
    invB u v u v lam = (1 + lam ^ 2) * (u ^ 2 + v ^ 2) := by
  simp only [invB]; ring

/-- At `(g₁, g₂) = (u, v)` and `(h₁, h₂) = (u, v)`, `𝔅 > 0` whenever `(u, v) ≠ (0, 0)`. -/
theorem invB_self_pos {u v : ℝ} (huv : u ^ 2 + v ^ 2 ≠ 0) (lam : ℝ) :
    0 < invB u v u v lam := by
  rw [invB_self_eq]
  have hr2 : 0 < u ^ 2 + v ^ 2 := lt_of_le_of_ne (by positivity) huv.symm
  have hlam : 0 < 1 + lam ^ 2 := by positivity
  exact mul_pos hlam hr2

/-- **Orthonormal tangent and normal frame of $\mathcal{H}_{(1,1)}$ for real `λ ∈ ℝ`.**
At every regular point `p = !₂[u, v]` (`ω = u + i v ≠ 0` and `ω⁴ ≠ 1`), the normalized coordinate
tangents `e₁ = p⁻¹ᐟ² ∂₀X(p)`, `e₂ = p⁻¹ᐟ² ∂₁X(p)` together with `n₁, n₂` form an orthonormal
frame in `ℝ⁴`. -/
theorem henneberg11Surface_real_orthonormal_frame (lam : ℝ) {u v : ℝ}
    (huv : u ^ 2 + v ^ 2 ≠ 0) (h4 : (⟨u, v⟩ : ℂ) ^ 4 ≠ 1) :
    let p : ℝ² := !₂[u, v]
    let pfac := metricFactorP u v u v u v lam
    let e₁ := (Real.sqrt pfac)⁻¹ • paramTangent2D (henneberg11Surface (lam : ℂ)) p 0
    let e₂ := (Real.sqrt pfac)⁻¹ • paramTangent2D (henneberg11Surface (lam : ℂ)) p 1
    let n₁ := normalVec1 u v u v u v lam
    let n₂ := normalVec2 u v u v u v lam
    ⟪e₁, e₁⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      ⟪n₁, n₁⟫ = 1 ∧ ⟪n₂, n₂⟫ = 1 ∧ ⟪n₁, n₂⟫ = 0 ∧
      ⟪n₁, e₁⟫ = 0 ∧ ⟪n₁, e₂⟫ = 0 ∧ ⟪n₂, e₁⟫ = 0 ∧ ⟪n₂, e₂⟫ = 0 := by
  dsimp only
  obtain ⟨ht0, ht1⟩ := paramTangent2D_henneberg11Surface_real lam huv
  rw [ht0, ht1]
  exact case2_orthonormal_frame huv (invA_add_one_pos_of_pow_four_ne_one h4)
    (invB_self_pos huv lam)

/-- Non-vacuity witness for the Case 2 orthonormal frame: for every `λ : ℝ`, `(u, v) = (2, 0)`
satisfies `(u, v) ≠ (0, 0)`, `ω⁴ = 16 ≠ 1`, `𝔄 + 1 > 0`, `𝔅 > 0`, and yields a full orthonormal
frame `{e₁, e₂, n₁, n₂}` in `ℝ⁴`. -/
theorem exists_case2_orthonormal_frame_witness (lam : ℝ) :
    ∃ u v : ℝ, u ^ 2 + v ^ 2 ≠ 0 ∧ (⟨u, v⟩ : ℂ) ^ 4 ≠ 1 ∧
      0 < invA u v + 1 ∧ 0 < invB u v u v lam ∧
      let p : ℝ² := !₂[u, v]
      let pfac := metricFactorP u v u v u v lam
      let e₁ := (Real.sqrt pfac)⁻¹ • paramTangent2D (henneberg11Surface (lam : ℂ)) p 0
      let e₂ := (Real.sqrt pfac)⁻¹ • paramTangent2D (henneberg11Surface (lam : ℂ)) p 1
      let n₁ := normalVec1 u v u v u v lam
      let n₂ := normalVec2 u v u v u v lam
      ⟪e₁, e₁⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
        ⟪n₁, n₁⟫ = 1 ∧ ⟪n₂, n₂⟫ = 1 ∧ ⟪n₁, n₂⟫ = 0 ∧
        ⟪n₁, e₁⟫ = 0 ∧ ⟪n₁, e₂⟫ = 0 ∧ ⟪n₂, e₁⟫ = 0 ∧ ⟪n₂, e₂⟫ = 0 := by
  have huv : (2 : ℝ) ^ 2 + 0 ^ 2 ≠ 0 := by norm_num
  have h4 : (⟨2, 0⟩ : ℂ) ^ 4 ≠ 1 := by
    rw [show (⟨2, 0⟩ : ℂ) = 2 by apply Complex.ext <;> simp]; norm_num
  exact ⟨2, 0, huv, h4, invA_add_one_pos_of_pow_four_ne_one h4, invB_self_pos huv lam,
    henneberg11Surface_real_orthonormal_frame lam huv h4⟩

/-- Real-`λ` coordinate parametrization of $\mathcal{H}_{(1,1)}$ (`Henneberg_arXiv_corrected.tex`,
lines 532–542). -/
@[expose, nolint defsWithUnderscore] def henneberg11RealLamParam (lam u v : ℝ) : ℝ⁴ :=
  let r2 := u ^ 2 + v ^ 2
  WithLp.toLp 2
    ![u - (1 + lam ^ 2) / 3 * (u ^ 3 - 3 * u * v ^ 2) + (u ^ 3 - 3 * u * v ^ 2) / (3 * r2 ^ 3) -
        (1 + lam ^ 2) * (u / r2),
      -v - (1 + lam ^ 2) / 3 * (3 * u ^ 2 * v - v ^ 3) + (3 * u ^ 2 * v - v ^ 3) / (3 * r2 ^ 3) +
        (1 + lam ^ 2) * (v / r2),
      u ^ 2 - v ^ 2 + (u ^ 2 - v ^ 2) / r2 ^ 2,
      lam * (u ^ 2 - v ^ 2 + (u ^ 2 - v ^ 2) / r2 ^ 2)]

/-- Unfolding identity for `henneberg11RealLamParam`. -/
theorem henneberg11RealLamParam_def (lam u v : ℝ) :
    henneberg11RealLamParam lam u v =
      let r2 := u ^ 2 + v ^ 2
      WithLp.toLp 2
        ![u - (1 + lam ^ 2) / 3 * (u ^ 3 - 3 * u * v ^ 2) +
            (u ^ 3 - 3 * u * v ^ 2) / (3 * r2 ^ 3) - (1 + lam ^ 2) * (u / r2),
          -v - (1 + lam ^ 2) / 3 * (3 * u ^ 2 * v - v ^ 3) +
            (3 * u ^ 2 * v - v ^ 3) / (3 * r2 ^ 3) + (1 + lam ^ 2) * (v / r2),
          u ^ 2 - v ^ 2 + (u ^ 2 - v ^ 2) / r2 ^ 2,
          lam * (u ^ 2 - v ^ 2 + (u ^ 2 - v ^ 2) / r2 ^ 2)] := rfl

/-- For real `lam : ℝ`, `henneberg11Surface (lam : ℂ) !₂[u, v]` coincides with
`henneberg11RealLamParam lam u v`. -/
theorem henneberg11Surface_ofReal_eq (lam u v : ℝ) :
    henneberg11Surface (lam : ℂ) !₂[u, v] = henneberg11RealLamParam lam u v := by
  have hcast : (lam : ℂ) = ⟨lam, 0⟩ := rfl
  rw [hcast, henneberg11Surface_eq_realParam]
  ext k; fin_cases k <;> simp [henneberg11RealParam, henneberg11RealLamParam] <;> ring

/-- Normal projection `P_N(a)` onto the normal plane of `X : ℝ² → ℝ⁴` at `p`
(`Henneberg_arXiv_corrected.tex`, lines 504–507). -/
@[nolint defsWithUnderscore] def normalProj2D (X : ℝ² → ℝ⁴) (p : ℝ²) (a : ℝ⁴) : ℝ⁴ :=
  let Xu := paramTangent2D X p 0
  let Xv := paramTangent2D X p 1
  let E := ⟪Xu, Xu⟫
  a - (⟪a, Xu⟫ / E) • Xu - (⟪a, Xv⟫ / E) • Xv

/-- First Gram--Schmidt unit normal `n₁ = P_N(a) / |P_N(a)|`
(`Henneberg_arXiv_corrected.tex`, line 512). -/
@[nolint defsWithUnderscore] def gsNormal1 (X : ℝ² → ℝ⁴) (p : ℝ²) (a : ℝ⁴) : ℝ⁴ :=
  ‖normalProj2D X p a‖⁻¹ • normalProj2D X p a

/-- Unnormalized second Gram--Schmidt normal `ñ₂ = P_N(b) - ⟨P_N(b), n₁⟩ n₁`
(`Henneberg_arXiv_corrected.tex`, lines 517–518). -/
@[nolint defsWithUnderscore] def gsNormal2Tilde (X : ℝ² → ℝ⁴) (p : ℝ²) (a b : ℝ⁴) : ℝ⁴ :=
  normalProj2D X p b - ⟪normalProj2D X p b, gsNormal1 X p a⟫ • gsNormal1 X p a

/-- Second Gram--Schmidt unit normal `n₂ = ñ₂ / |ñ₂|`
(`Henneberg_arXiv_corrected.tex`, lines 520–521). -/
@[nolint defsWithUnderscore] def gsNormal2 (X : ℝ² → ℝ⁴) (p : ℝ²) (a b : ℝ⁴) : ℝ⁴ :=
  ‖gsNormal2Tilde X p a b‖⁻¹ • gsNormal2Tilde X p a b

private lemma inner_normalProj2D_tangent {X : ℝ² → ℝ⁴} {p : ℝ²}
    (hconf : IsConformalAt2D X p) (h0 : paramTangent2D X p 0 ≠ 0) (c : ℝ⁴) :
    ⟪normalProj2D X p c, paramTangent2D X p 0⟫ = 0 ∧
      ⟪normalProj2D X p c, paramTangent2D X p 1⟫ = 0 := by
  have hE : ⟪paramTangent2D X p 0, paramTangent2D X p 0⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hXvXu : ⟪paramTangent2D X p 1, paramTangent2D X p 0⟫ = 0 := by
    rw [real_inner_comm, hconf.2]
  refine ⟨?_, ?_⟩
  · simp only [normalProj2D, inner_sub_left, real_inner_smul_left, hXvXu]
    field_simp [hE]; ring
  · simp only [normalProj2D, inner_sub_left, real_inner_smul_left, hconf.2, ← hconf.1]
    field_simp [hE]; ring

/-- **Local Gram--Schmidt orthonormal frame (`Henneberg_arXiv_corrected.tex`, lines 495–525).**
At any regular conformal point `p` (`IsConformalAt2D X p`, `∂₀X(p) ≠ 0`), whenever `P_N(a) ≠ 0`
and `ñ₂ ≠ 0`, `{e₁, e₂, n₁, n₂}` is an orthonormal frame in `ℝ⁴`. -/
theorem gramSchmidt_normal_frame_of_isConformalAt2D {X : ℝ² → ℝ⁴} {p : ℝ²} {a b : ℝ⁴}
    (hconf : IsConformalAt2D X p) (h0 : paramTangent2D X p 0 ≠ 0)
    (ha : normalProj2D X p a ≠ 0) (hb : gsNormal2Tilde X p a b ≠ 0) :
    let Xu := paramTangent2D X p 0
    let Xv := paramTangent2D X p 1
    let E := ⟪Xu, Xu⟫
    let e₁ := (Real.sqrt E)⁻¹ • Xu
    let e₂ := (Real.sqrt E)⁻¹ • Xv
    let n₁ := gsNormal1 X p a
    let n₂ := gsNormal2 X p a b
    Orthonormal ℝ ![e₁, e₂, n₁, n₂] ∧
      (⟪e₁, e₁⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
        ⟪n₁, n₁⟫ = 1 ∧ ⟪n₂, n₂⟫ = 1 ∧ ⟪n₁, n₂⟫ = 0 ∧
        ⟪n₁, e₁⟫ = 0 ∧ ⟪n₁, e₂⟫ = 0 ∧ ⟪n₂, e₁⟫ = 0 ∧ ⟪n₂, e₂⟫ = 0) := by
  dsimp only
  let Xu := paramTangent2D X p 0; let Xv := paramTangent2D X p 1; let E := ⟪Xu, Xu⟫
  have hE_pos : 0 < E := by dsimp only [E]; rw [real_inner_self_eq_norm_sq]; positivity
  have hsqE : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE_pos.le
  have hunit {v : ℝ⁴} (hv : v ≠ 0) : ⟪‖v‖⁻¹ • v, ‖v‖⁻¹ • v⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hv]
  obtain ⟨ha0, ha1⟩ := inner_normalProj2D_tangent hconf h0 a
  obtain ⟨hb0, hb1⟩ := inner_normalProj2D_tangent hconf h0 b
  have he11 : ⟪(Real.sqrt E)⁻¹ • Xu, (Real.sqrt E)⁻¹ • Xu⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right]
    calc (Real.sqrt E)⁻¹ * ((Real.sqrt E)⁻¹ * E) = E / Real.sqrt E ^ 2 := by ring
      _ = 1 := by rw [hsqE, div_self hE_pos.ne']
  have he22 : ⟪(Real.sqrt E)⁻¹ • Xv, (Real.sqrt E)⁻¹ • Xv⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, show ⟪Xv, Xv⟫ = E from hconf.1.symm]
    calc (Real.sqrt E)⁻¹ * ((Real.sqrt E)⁻¹ * E) = E / Real.sqrt E ^ 2 := by ring
      _ = 1 := by rw [hsqE, div_self hE_pos.ne']
  have he12 : ⟪(Real.sqrt E)⁻¹ • Xu, (Real.sqrt E)⁻¹ • Xv⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hconf.2, mul_zero, mul_zero]
  have hn11 : ⟪gsNormal1 X p a, gsNormal1 X p a⟫ = 1 := hunit ha
  have hn22 : ⟪gsNormal2 X p a b, gsNormal2 X p a b⟫ = 1 := hunit hb
  have hn1e1 : ⟪gsNormal1 X p a, (Real.sqrt E)⁻¹ • Xu⟫ = 0 := by
    rw [gsNormal1, real_inner_smul_left, real_inner_smul_right, ha0, mul_zero, mul_zero]
  have hn1e2 : ⟪gsNormal1 X p a, (Real.sqrt E)⁻¹ • Xv⟫ = 0 := by
    rw [gsNormal1, real_inner_smul_left, real_inner_smul_right, ha1, mul_zero, mul_zero]
  have htn20 : ⟪gsNormal2Tilde X p a b, Xu⟫ = 0 := by
    rw [gsNormal2Tilde, inner_sub_left, real_inner_smul_left, hb0, gsNormal1,
      real_inner_smul_left, ha0]; ring
  have htn21 : ⟪gsNormal2Tilde X p a b, Xv⟫ = 0 := by
    rw [gsNormal2Tilde, inner_sub_left, real_inner_smul_left, hb1, gsNormal1,
      real_inner_smul_left, ha1]; ring
  have htn2n1 : ⟪gsNormal2Tilde X p a b, gsNormal1 X p a⟫ = 0 := by
    rw [gsNormal2Tilde, inner_sub_left, real_inner_smul_left, hn11, mul_one, sub_self]
  have hn12 : ⟪gsNormal1 X p a, gsNormal2 X p a b⟫ = 0 := by
    rw [real_inner_comm, gsNormal2, real_inner_smul_left, htn2n1, mul_zero]
  have hn2e1 : ⟪gsNormal2 X p a b, (Real.sqrt E)⁻¹ • Xu⟫ = 0 := by
    rw [gsNormal2, real_inner_smul_left, real_inner_smul_right, htn20, mul_zero, mul_zero]
  have hn2e2 : ⟪gsNormal2 X p a b, (Real.sqrt E)⁻¹ • Xv⟫ = 0 := by
    rw [gsNormal2, real_inner_smul_left, real_inner_smul_right, htn21, mul_zero, mul_zero]
  refine ⟨?_, he11, he22, he12, hn11, hn22, hn12, hn1e1, hn1e2, hn2e1, hn2e2⟩
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;> dsimp
  all_goals first
    | exact he11 | exact he22 | exact he12 | exact hn11 | exact hn22 | exact hn12
    | exact hn1e1 | exact hn1e2 | exact hn2e1 | exact hn2e2
    | (rw [real_inner_comm]; first
        | exact he12 | exact hn12 | exact hn1e1 | exact hn1e2 | exact hn2e1 | exact hn2e2)

private lemma paramTangent2D_henneberg11Surface_ne_zero (lam : ℂ) {q : ℝ²}
    (hq0 : r2ToComplex q ≠ 0) (hq4 : r2ToComplex q ^ 4 ≠ 1) :
    paramTangent2D (henneberg11Surface lam) q 0 ≠ 0 := by
  have hsurf : henneberg11Surface lam =
      complexCurveRealPart (hennebergGeneralCurve 1 1 lam 0) :=
    funext fun z ↦ henneberg11Surface_eq_generalSurface lam z
  obtain ⟨_, hnorm⟩ := isConformalAt2D_complexCurveRealPart_of_null
    (hasDerivAt_hennebergGeneralCurve odd_one odd_one lam 0 hq0)
    (weierstrassFourForm_null _ _ _)
  rw [← hsurf, weierstrassFourForm_norm_sq, ← henneberg11Data_eq_generalData lam hq0] at hnorm
  intro h0
  rw [h0, inner_zero_left] at hnorm
  have hf_ne : 2 * (1 - r2ToComplex q ^ (-4 : ℤ)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
    intro h1; apply hq4
    have hm : r2ToComplex q ^ (4 : ℤ) * r2ToComplex q ^ (-4 : ℤ) = r2ToComplex q ^ (4 : ℤ) := by
      rw [← h1, mul_one]
    rw [← zpow_add₀ hq0] at hm; norm_num at hm; exact hm.symm
  simp only [henneberg11Data] at hnorm
  have hpos : 0 < 1 + 2 * ‖r2ToComplex q‖ ^ 2 + 2 * ‖lam * r2ToComplex q‖ ^ 2 +
      ‖r2ToComplex q ^ 2 + (lam * r2ToComplex q) ^ 2‖ ^ 2 := by positivity
  have hn0 : ‖2 * (1 - r2ToComplex q ^ (-4 : ℤ))‖ ^ 2 = 0 := by nlinarith
  exact hf_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hn0))

private lemma continuous_r2ToComplex : Continuous r2ToComplex :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := r2ToComplex
       map_add' := fun p q ↦ by apply Complex.ext <;> simp [r2ToComplex_def]
       map_smul' := fun c p ↦ by apply Complex.ext <;> simp [r2ToComplex_def] } : ℝ² →ₗ[ℝ] ℂ)

private lemma continuousAt_paramTangent2D_henneberg11Surface (lam : ℂ) {p : ℝ²}
    (hp0 : r2ToComplex p ≠ 0) :
    ContinuousAt (fun q ↦ paramTangent2D (henneberg11Surface lam) q 0) p ∧
      ContinuousAt (fun q ↦ paramTangent2D (henneberg11Surface lam) q 1) p := by
  let Φ : ℂ → Fin 4 → ℂ := fun w ↦
    weierstrassFourForm (2 * (1 - w ^ (-4 : ℤ))) w (lam * w)
  have hΦ_cont : ∀ k : Fin 4, ContinuousAt (fun q : ℝ² ↦ Φ (r2ToComplex q) k) p := fun k ↦ by
    have hw : ContinuousAt r2ToComplex p := continuous_r2ToComplex.continuousAt
    have hf : ContinuousAt (fun q ↦ 2 * (1 - r2ToComplex q ^ (-4 : ℤ))) p :=
      continuousAt_const.mul (continuousAt_const.sub (hw.zpow₀ (-4) (Or.inl hp0)))
    fin_cases k
    · exact (continuousAt_const.mul hf).mul
        ((continuousAt_const.sub (hw.pow 2)).sub ((continuousAt_const.mul hw).pow 2))
    · exact (continuousAt_const.mul hf).mul
        ((continuousAt_const.add (hw.pow 2)).add ((continuousAt_const.mul hw).pow 2))
    · exact hf.mul hw
    · exact hf.mul (continuousAt_const.mul hw)
  have hev : ∀ q : ℝ², r2ToComplex q ≠ 0 →
      paramTangent2D (henneberg11Surface lam) q 0 =
        WithLp.toLp 2 (fun k ↦ (Φ (r2ToComplex q) k).re) ∧
      paramTangent2D (henneberg11Surface lam) q 1 =
        WithLp.toLp 2 (fun k ↦ -(Φ (r2ToComplex q) k).im) := fun q hq0 ↦ by
    have hsurf : henneberg11Surface lam =
        complexCurveRealPart (hennebergGeneralCurve 1 1 lam 0) :=
      funext fun z ↦ henneberg11Surface_eq_generalSurface lam z
    have hd : ∀ k, HasDerivAt (fun z ↦ hennebergGeneralCurve 1 1 lam 0 z k)
        (Φ (r2ToComplex q) k) (r2ToComplex q) := fun k ↦ by
      have hdk := hasDerivAt_hennebergGeneralCurve odd_one odd_one lam 0 hq0 k
      rwa [← henneberg11Data_eq_generalData lam hq0] at hdk
    rw [hsurf]; exact paramTangent2D_complexCurveRealPart hd
  have hnhds : ∀ᶠ q in 𝓝 p, r2ToComplex q ≠ 0 :=
    (isOpen_ne.preimage continuous_r2ToComplex).mem_nhds hp0
  refine ⟨?_, ?_⟩
  · refine ((PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).continuousAt.comp
      (continuousAt_pi.mpr fun k ↦ Complex.continuous_re.continuousAt.comp
        (hΦ_cont k))).congr_of_eventuallyEq (hnhds.mono fun q hq ↦ (hev q hq).1)
  · refine ((PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).continuousAt.comp
      (continuousAt_pi.mpr fun k ↦ (Complex.continuous_im.continuousAt.comp
        (hΦ_cont k)).neg)).congr_of_eventuallyEq (hnhds.mono fun q hq ↦ (hev q hq).2)

/-- **Local Gram--Schmidt orthonormal frame along $\mathcal{H}_{(1,1)}$
(`Henneberg_arXiv_corrected.tex`, lines 495–526).**
At any regular point `p` (`ω ≠ 0`, `ω⁴ ≠ 1`), there exist an open neighborhood `U` of `p` and
constant vectors `a, b : ℝ⁴` such that `normalProj2D`, `gsNormal2Tilde` do not vanish on `U` and
`{e₁, e₂, n₁, n₂}` is an orthonormal frame throughout `U`. -/
theorem exists_local_gramSchmidt_normal_frame_henneberg11 (lam : ℂ) {p : ℝ²}
    (hp0 : r2ToComplex p ≠ 0) (hp4 : r2ToComplex p ^ 4 ≠ 1) :
    ∃ (U : Set ℝ²) (a b : ℝ⁴), IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U,
      r2ToComplex q ≠ 0 ∧ r2ToComplex q ^ 4 ≠ 1 ∧
        normalProj2D (henneberg11Surface lam) q a ≠ 0 ∧
        gsNormal2Tilde (henneberg11Surface lam) q a b ≠ 0 ∧
        let Xu := paramTangent2D (henneberg11Surface lam) q 0
        let Xv := paramTangent2D (henneberg11Surface lam) q 1
        let E := ⟪Xu, Xu⟫
        let e₁ := (Real.sqrt E)⁻¹ • Xu
        let e₂ := (Real.sqrt E)⁻¹ • Xv
        let n₁ := gsNormal1 (henneberg11Surface lam) q a
        let n₂ := gsNormal2 (henneberg11Surface lam) q a b
        Orthonormal ℝ ![e₁, e₂, n₁, n₂] := by
  let X := henneberg11Surface lam
  let T : Submodule ℝ ℝ⁴ := Submodule.span ℝ {paramTangent2D X p 0, paramTangent2D X p 1}
  have hT_le : Module.finrank ℝ T ≤ 2 := by
    classical
    let s : Finset ℝ⁴ := {paramTangent2D X p 0, paramTangent2D X p 1}
    have hs : T = Submodule.span ℝ (s : Set ℝ⁴) := by simp [T, s]
    have hcard : (s : Set ℝ⁴).toFinset.card ≤ 2 := by
      rw [Finset.toFinset_coe]
      exact (Finset.card_insert_le (paramTangent2D X p 0)
        {paramTangent2D X p 1}).trans (by simp)
    rw [hs]; exact (finrank_span_le_card (R := ℝ) (s : Set ℝ⁴)).trans hcard
  have hTperp_ge : 2 ≤ Module.finrank ℝ Tᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal T
    rw [finrank_euclideanSpace_fin] at hsum; omega
  let ob := stdOrthonormalBasis ℝ Tᗮ
  let i0 : Fin (Module.finrank ℝ Tᗮ) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ Tᗮ) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let a : ℝ⁴ := (ob i0 : ℝ⁴); let b : ℝ⁴ := (ob i1 : ℝ⁴)
  have htan_orth {v : ℝ⁴} (hv : v ∈ Tᗮ) :
      ⟪v, paramTangent2D X p 0⟫ = 0 ∧ ⟪v, paramTangent2D X p 1⟫ = 0 := by
    rw [Submodule.mem_orthogonal] at hv
    exact ⟨by rw [real_inner_comm]; exact hv _ (Submodule.subset_span (by simp)),
      by rw [real_inner_comm]; exact hv _ (Submodule.subset_span (by simp))⟩
  have ha_tan : ⟪a, paramTangent2D X p 0⟫ = 0 ∧ ⟪a, paramTangent2D X p 1⟫ = 0 :=
    htan_orth (ob i0).2
  have hb_tan : ⟪b, paramTangent2D X p 0⟫ = 0 ∧ ⟪b, paramTangent2D X p 1⟫ = 0 :=
    htan_orth (ob i1).2
  have hob := ob.orthonormal; rw [orthonormal_iff_ite] at hob
  have haa : ‖a‖ = 1 := by
    have h := hob i0 i0
    simp only [↓reduceIte, Submodule.coe_inner, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg a]
  have hba : ⟪b, a⟫ = 0 := by
    have h := hob i1 i0
    simp only [hi01.symm, ↓reduceIte, Submodule.coe_inner] at h; exact h
  have hbb : ‖b‖ = 1 := by
    have h := hob i1 i1
    simp only [↓reduceIte, Submodule.coe_inner, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg b]
  have hPa_eq : normalProj2D X p a = a := by
    simp only [normalProj2D, ha_tan.1, ha_tan.2, zero_div, zero_smul, sub_zero]
  have hPb_eq : normalProj2D X p b = b := by
    simp only [normalProj2D, hb_tan.1, hb_tan.2, zero_div, zero_smul, sub_zero]
  have hgs1_eq : gsNormal1 X p a = a := by simp [gsNormal1, hPa_eq, haa]
  have hgs2_eq : gsNormal2Tilde X p a b = b := by simp [gsNormal2Tilde, hPb_eq, hgs1_eq, hba]
  have hPa_ne : normalProj2D X p a ≠ 0 := by
    rw [hPa_eq]; exact norm_ne_zero_iff.mp (by rw [haa]; exact one_ne_zero)
  have hgs2_ne : gsNormal2Tilde X p a b ≠ 0 := by
    rw [hgs2_eq]; exact norm_ne_zero_iff.mp (by rw [hbb]; exact one_ne_zero)
  obtain ⟨hc0, hc1⟩ := continuousAt_paramTangent2D_henneberg11Surface lam hp0
  have hE_ne : ⟪paramTangent2D X p 0, paramTangent2D X p 0⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2
      (norm_ne_zero_iff.mpr (paramTangent2D_henneberg11Surface_ne_zero lam hp0 hp4))
  have hcN (c : ℝ⁴) : ContinuousAt (fun q ↦ normalProj2D X q c) p :=
    (continuousAt_const.sub
      (((ContinuousAt.inner (𝕜 := ℝ) continuousAt_const hc0).div
        (ContinuousAt.inner (𝕜 := ℝ) hc0 hc0) hE_ne).smul hc0)).sub
      (((ContinuousAt.inner (𝕜 := ℝ) continuousAt_const hc1).div
        (ContinuousAt.inner (𝕜 := ℝ) hc0 hc0) hE_ne).smul hc1)
  have hcgs1 : ContinuousAt (fun q ↦ gsNormal1 X q a) p :=
    ((hcN a).norm.inv₀ (norm_ne_zero_iff.mpr hPa_ne)).smul (hcN a)
  have hcgs2 : ContinuousAt (fun q ↦ gsNormal2Tilde X q a b) p :=
    (hcN b).sub ((ContinuousAt.inner (𝕜 := ℝ) (hcN b) hcgs1).smul hcgs1)
  have hev : ∀ᶠ q in 𝓝 p, r2ToComplex q ≠ 0 ∧ r2ToComplex q ^ 4 ≠ 1 ∧
      normalProj2D X q a ≠ 0 ∧ gsNormal2Tilde X q a b ≠ 0 :=
    Filter.Eventually.and ((isOpen_ne.preimage continuous_r2ToComplex).mem_nhds hp0)
      (Filter.Eventually.and
        ((isOpen_ne.preimage (continuous_r2ToComplex.pow 4)).mem_nhds hp4)
        (Filter.Eventually.and ((hcN a).eventually_ne hPa_ne)
          (hcgs2.eventually_ne hgs2_ne)))
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_nhds_iff.mp hev
  refine ⟨U, a, b, hU_open, hpU, fun q hq ↦ ?_⟩
  obtain ⟨hq0, hq4, hqa, hqb⟩ := hU_sub hq
  refine ⟨hq0, hq4, hqa, hqb, (gramSchmidt_normal_frame_of_isConformalAt2D
    (isConformalAt2D_henneberg11Surface lam hq0)
    (paramTangent2D_henneberg11Surface_ne_zero lam hq0 hq4) hqa hqb).1⟩

end CaseTwo

/-! ### Cases 2.1 and 2.2: `λ = 0` reduction, hyperplane containment for real `λ`, and 4D span -/

section CasesTwoOneAndTwoTwo

/-- **Case 2.1 (`λ = 0`, vanishing Gauss map).** At `λ = 0`, the second Gauss map `h(ω) = λ ω` of
`henneberg11Data 0` vanishes identically (`Henneberg_arXiv_corrected.tex`, lines 547–554). -/
theorem henneberg11Data_zero_h (w : ℂ) : (henneberg11Data 0 w).2.2 = 0 := by
  simp [henneberg11Data]

/-- **Case 2.1 (`λ = 0`).** At `λ = 0`, the fourth coordinate of `henneberg11Surface 0` vanishes
identically and its first three coordinates coincide with `2 • classicalHennebergSurface`
(`Henneberg_arXiv_corrected.tex`, lines 553–554). -/
theorem henneberg11Surface_zero_three (p : ℝ²) :
    henneberg11Surface 0 p 3 = 0 ∧
      WithLp.toLp 2 ![henneberg11Surface 0 p 0, henneberg11Surface 0 p 1,
        henneberg11Surface 0 p 2] = (2 : ℝ) • classicalHennebergSurface p := by
  refine ⟨by simp [henneberg11Surface, henneberg11Curve], ?_⟩
  ext k
  fin_cases k
  · rw [classicalHennebergSurface_def, classicalHennebergCurve_def]
    simp [henneberg11Surface, henneberg11Curve]; ring
  · rw [classicalHennebergSurface_def, classicalHennebergCurve_def]
    simp [henneberg11Surface, henneberg11Curve]; ring
  · rw [classicalHennebergSurface_def, classicalHennebergCurve_def]
    simp [henneberg11Surface, henneberg11Curve]

/-- **Case 2.2 (`λ ∈ ℝ`).** For any real `λ : ℝ` and `(u, v) ∈ ℝ²`, the fourth coordinate
satisfies `X₄(u, v) = λ X₃(u, v)`, so `henneberg11Surface (λ : ℂ)` lies inside the 3-dimensional
linear hyperplane `{x : ℝ⁴ | x 3 = λ * x 2}` (`Henneberg_arXiv_corrected.tex`, lines 558–565). -/
theorem henneberg11RealLamParam_three_eq_mul_two (lam u v : ℝ) :
    henneberg11Surface (lam : ℂ) !₂[u, v] 3 = lam * henneberg11Surface (lam : ℂ) !₂[u, v] 2 := by
  rw [henneberg11Surface_ofReal_eq]
  simp [henneberg11RealLamParam]

/-- **Case 2.2 (`λ ∈ ℝ`, containment in a 3-dimensional linear subspace).**
For every real `λ : ℝ` (including `λ ≠ 0`), the entire image of `henneberg11Surface (λ : ℂ)`
lies in a 3-dimensional linear subspace `{x : ℝ⁴ | x 3 = λ * x 2}` of `ℝ⁴`
(`Henneberg_arXiv_corrected.tex`, lines 558–565). -/
theorem henneberg11Surface_real_in_three_dim_subspace (lam : ℝ) :
    ∃ W : Submodule ℝ ℝ⁴,
      Module.finrank ℝ W = 3 ∧ ∀ p : ℝ², henneberg11Surface (lam : ℂ) p ∈ W := by
  let v0 : ℝ⁴ := EuclideanSpace.single 0 1
  let v1 : ℝ⁴ := EuclideanSpace.single 1 1
  let v2 : ℝ⁴ := EuclideanSpace.single 2 1 + lam • EuclideanSpace.single 3 1
  let W : Submodule ℝ ℝ⁴ := Submodule.span ℝ {v0, v1, v2}
  refine ⟨W, ?_, ?_⟩
  · have hli : LinearIndependent ℝ ![v0, v1, v2] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrArg (fun x : ℝ⁴ ↦ x 0) hc
      have h1 := congrArg (fun x : ℝ⁴ ↦ x 1) hc
      have h2 := congrArg (fun x : ℝ⁴ ↦ x 2) hc
      simp [Fin.sum_univ_three, v0, v1, v2, EuclideanSpace.single] at h0 h1 h2
      intro i; fin_cases i <;> simp [h0, h1, h2]
    have hrange : Set.range ![v0, v1, v2] = {v0, v1, v2} := by ext x; simp; tauto
    rw [← show Submodule.span ℝ (Set.range ![v0, v1, v2]) = W by rw [hrange],
      finrank_span_eq_card hli, Fintype.card_fin]
  · intro p
    have hp : p = !₂[p 0, p 1] := by ext i; fin_cases i <;> rfl
    rw [hp, henneberg11Surface_ofReal_eq]
    set X := henneberg11RealLamParam lam (p 0) (p 1)
    have hdecomp : X = X 0 • v0 + X 1 • v1 + X 2 • v2 := by
      ext k; fin_cases k <;>
        simp [X, henneberg11RealLamParam_def, v0, v1, v2, EuclideanSpace.single]; ring
    rw [hdecomp]
    exact W.add_mem (W.add_mem (W.smul_mem _ (Submodule.subset_span (by simp)))
      (W.smul_mem _ (Submodule.subset_span (by simp))))
      (W.smul_mem _ (Submodule.subset_span (by simp)))

/-- **Case 2.2 non-vacuity witness (`λ = 1 ∈ ℝ \ {0}`).**
At `λ = 1` and the regular immersion point `p = !₂[2, 0]` (`ω = 2 ≠ 0`, `ω⁴ = 16 ≠ 1`),
`henneberg11Surface (1 : ℂ)` is a minimal immersion (`TauCeti.IsMinimalAt`) whose entire image
lies in a 3-dimensional linear subspace of `ℝ⁴` (`Henneberg_arXiv_corrected.tex`, lines 558–565). -/
theorem exists_case22_real_lam_three_dim_witness :
    ∃ (lam : ℝ) (p : ℝ²), lam ≠ 0 ∧ r2ToComplex p ≠ 0 ∧ r2ToComplex p ^ 4 ≠ 1 ∧
      TauCeti.IsMinimalAt (henneberg11Surface (lam : ℂ)) p ∧
      ∃ W : Submodule ℝ ℝ⁴,
        Module.finrank ℝ W = 3 ∧ ∀ q : ℝ², henneberg11Surface (lam : ℂ) q ∈ W := by
  have h2 : r2ToComplex (!₂[(2 : ℝ), 0] : ℝ²) = 2 := by
    apply Complex.ext <;> simp [r2ToComplex_def]
  have hp0 : r2ToComplex (!₂[(2 : ℝ), 0] : ℝ²) ≠ 0 := by rw [h2]; norm_num
  have hp4 : r2ToComplex (!₂[(2 : ℝ), 0] : ℝ²) ^ 4 ≠ 1 := by rw [h2]; norm_num
  exact ⟨1, !₂[2, 0], one_ne_zero, hp0, hp4, isMinimalAt_henneberg11Surface (1 : ℂ) hp0 hp4,
    henneberg11Surface_real_in_three_dim_subspace 1⟩

/-- **Case 2.2 (`λ ∈ ℝ \ {0}`, injective Gauss maps).** For every nonzero real `λ : ℝ`, both
Toda--Güler Gauss maps `g(ω) = ω` and `h(ω) = λ ω`, as well as their Kawakami--Watanabe
combinations `g₁(ω) = g(ω) + i h(ω)` and `g₂(ω) = i h(ω) - g(ω)`, are injective on `ℂ`
(`Henneberg_arXiv_corrected.tex`, Section 3.3, Case 2.2). -/
theorem henneberg11_gaussMaps_injective {lam : ℝ} (hlam : lam ≠ 0) :
    Function.Injective (fun w : ℂ ↦ (henneberg11Data (lam : ℂ) w).2.1) ∧
      Function.Injective (fun w : ℂ ↦ (henneberg11Data (lam : ℂ) w).2.2) ∧
      Function.Injective
        (fun w : ℂ ↦ (henneberg11Data (lam : ℂ) w).2.1 +
          Complex.I * (henneberg11Data (lam : ℂ) w).2.2) ∧
      Function.Injective
        (fun w : ℂ ↦ Complex.I * (henneberg11Data (lam : ℂ) w).2.2 -
          (henneberg11Data (lam : ℂ) w).2.1) := by
  have hg : (fun w : ℂ ↦ (henneberg11Data (lam : ℂ) w).2.1) = id := by
    ext w; simp [henneberg11Data]
  have hh : (fun w : ℂ ↦ (henneberg11Data (lam : ℂ) w).2.2) = fun w ↦ (lam : ℂ) * w := by
    ext w; simp [henneberg11Data]
  have hg1 :
      (fun w : ℂ ↦ (henneberg11Data (lam : ℂ) w).2.1 +
        Complex.I * (henneberg11Data (lam : ℂ) w).2.2) =
        fun w ↦ (1 + Complex.I * (lam : ℂ)) * w := by
    ext w; simp only [henneberg11Data]; ring
  have hg2 :
      (fun w : ℂ ↦ Complex.I * (henneberg11Data (lam : ℂ) w).2.2 -
        (henneberg11Data (lam : ℂ) w).2.1) =
        fun w ↦ (Complex.I * (lam : ℂ) - 1) * w := by
    ext w; simp only [henneberg11Data]; ring
  have hc1 : (1 + Complex.I * (lam : ℂ)) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hc2 : (Complex.I * (lam : ℂ) - 1) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  rw [hg, hh, hg1, hg2]
  exact ⟨Function.injective_id, mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hlam),
    mul_right_injective₀ hc1, mul_right_injective₀ hc2⟩

/-- **Complex parameter (`Im(λ) ≠ 0`, regular locus).** Whenever `Im(λ) ≠ 0`, the regular
immersion locus (`ω ≠ 0` and `ω⁴ ≠ 1`) of `henneberg11Surface λ` already spans all of `ℝ⁴`. -/
theorem henneberg11Surface_regular_spans_R4_of_im_ne_zero {lam : ℂ} (him : lam.im ≠ 0) :
    Submodule.span ℝ {x : ℝ⁴ | ∃ p : ℝ²,
      r2ToComplex p ≠ 0 ∧ r2ToComplex p ^ 4 ≠ 1 ∧ henneberg11Surface lam p = x} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  set al := lam.re
  set be := lam.im
  have hlam : lam = ⟨al, be⟩ := Complex.eta lam
  let S := Submodule.span ℝ {y : ℝ⁴ | ∃ p : ℝ²,
    r2ToComplex p ≠ 0 ∧ r2ToComplex p ^ 4 ≠ 1 ∧ henneberg11Surface lam p = y}
  have hmem : ∀ u v : ℝ, u ^ 2 + v ^ 2 ≠ 0 → (⟨u, v⟩ : ℂ) ^ 4 ≠ 1 →
      henneberg11Surface lam !₂[u, v] ∈ S := by
    intro u v huv h4
    have hw : r2ToComplex (!₂[u, v] : ℝ²) = ⟨u, v⟩ := rfl
    refine Submodule.subset_span ⟨!₂[u, v], ?_, ?_, rfl⟩
    · intro h0; apply huv
      have hre := congrArg Complex.re h0; have him' := congrArg Complex.im h0
      rw [r2ToComplex_def] at hre him'; simp at hre him'; simp [hre, him']
    · rwa [hw]
  have h4_ne : ∀ u v : ℝ, ((⟨u, v⟩ : ℂ) ^ 4).re ≠ 1 → (⟨u, v⟩ : ℂ) ^ 4 ≠ 1 :=
    fun _ _ hre h1 ↦ hre (by rw [h1]; rfl)
  have hph0 := hmem (1 / 2) 0 (by norm_num) (h4_ne _ _ (by simp [pow_succ]; norm_num))
  have hpmh0 := hmem (-(1 / 2)) 0 (by norm_num) (h4_ne _ _ (by simp [pow_succ]; norm_num))
  have hp0h := hmem 0 (1 / 2) (by norm_num) (h4_ne _ _ (by simp [pow_succ]; norm_num))
  have hpm0h := hmem 0 (-(1 / 2)) (by norm_num) (h4_ne _ _ (by simp [pow_succ]; norm_num))
  have hp11 := hmem 1 1 (by norm_num) (h4_ne _ _ (by simp [pow_succ]; norm_num))
  have hpm1m1 := hmem (-1) (-1) (by norm_num) (h4_ne _ _ (by simp [pow_succ]; norm_num))
  have he3 : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈ S := by
    have h3be : -3 * be ≠ 0 := mul_ne_zero (by norm_num) him
    convert S.smul_mem (-3 * be)⁻¹ (S.add_mem hp11 hpm1m1) using 1
    rw [hlam, henneberg11Surface_eq_realParam, henneberg11Surface_eq_realParam]
    ext k; fin_cases k <;> simp [henneberg11RealParam, EuclideanSpace.single]
    all_goals field_simp [h3be]
    all_goals ring
  have he2 : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈ S := by
    convert S.sub_mem (S.smul_mem (2 / 17 : ℝ) (S.add_mem hph0 hpmh0))
      (S.smul_mem al he3) using 1
    rw [hlam, henneberg11Surface_eq_realParam, henneberg11Surface_eq_realParam]
    ext k; fin_cases k <;> simp [henneberg11RealParam, EuclideanSpace.single] <;> ring
  set c1 : ℝ := 1 + al ^ 2 - be ^ 2; set c2 : ℝ := 2 * al * be
  set a0 : ℝ := 1 - 49 / 76 * c1; set b0 : ℝ := 49 / 76 * c2
  have hw0 : WithLp.toLp 2 ![a0, -b0, 0, 0] ∈ S := by
    convert S.smul_mem (3 / 19 : ℝ) (S.sub_mem hph0 hpmh0) using 1
    rw [hlam, henneberg11Surface_eq_realParam, henneberg11Surface_eq_realParam]
    ext k; fin_cases k <;> simp [henneberg11RealParam, a0, b0, c1, c2] <;> ring
  have hw3 : WithLp.toLp 2 ![-b0, -a0, 0, 0] ∈ S := by
    convert S.smul_mem (3 / 19 : ℝ) (S.sub_mem hp0h hpm0h) using 1
    rw [hlam, henneberg11Surface_eq_realParam, henneberg11Surface_eq_realParam]
    ext k; fin_cases k <;> simp [henneberg11RealParam, a0, b0, c1, c2] <;> ring
  set det : ℝ := a0 ^ 2 + b0 ^ 2
  have hdet_ne : det ≠ 0 := by
    refine ne_of_gt ?_
    by_cases hal : al = 0
    · have ha0_eq : a0 = 27 / 76 + 49 / 76 * be ^ 2 := by dsimp only [a0, c1]; rw [hal]; ring
      nlinarith only [sq_pos_of_pos (by rw [ha0_eq]; positivity : 0 < a0), sq_nonneg b0]
    · have hb0_ne : b0 ≠ 0 := by
        dsimp only [b0, c2]
        exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num) hal) him)
      nlinarith only [sq_nonneg a0, sq_pos_of_ne_zero hb0_ne]
  have he0 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ S := by
    convert S.smul_mem det⁻¹ (S.sub_mem (S.smul_mem a0 hw0) (S.smul_mem b0 hw3)) using 1
    ext k; fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, one_ne_zero,
        Fin.reduceEq, not_false_eq_true, PiLp.single_eq_same, PiLp.single_eq_of_ne,
        PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        smul_eq_mul] <;>
      · field_simp [hdet_ne]; dsimp only [det]; ring
  have he1 : EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ∈ S := by
    convert S.smul_mem det⁻¹ (S.sub_mem (S.smul_mem (-b0) hw0) (S.smul_mem a0 hw3)) using 1
    ext k; fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, zero_ne_one,
        Fin.reduceEq, not_false_eq_true, PiLp.single_eq_same, PiLp.single_eq_of_ne,
        PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        smul_eq_mul] <;>
      · field_simp [hdet_ne]; dsimp only [det]; ring
  have hx : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 +
      x 2 • EuclideanSpace.single 2 1 + x 3 • EuclideanSpace.single 3 1 := by
    ext k; fin_cases k <;> simp [EuclideanSpace.single]
  rw [hx]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ he0) (S.smul_mem _ he1))
    (S.smul_mem _ he2)) (S.smul_mem _ he3)

/-- **Complex parameter (`Im(λ) ≠ 0`).** Whenever `Im(λ) ≠ 0`, the image of `henneberg11Surface λ`
on `ℝ² \ {0}` spans all of `ℝ⁴` (is not contained in any proper linear subspace of `ℝ⁴`). -/
theorem henneberg11Surface_spans_R4_of_im_ne_zero {lam : ℂ} (him : lam.im ≠ 0) :
    Submodule.span ℝ {x : ℝ⁴ | ∃ p : ℝ², r2ToComplex p ≠ 0 ∧ henneberg11Surface lam p = x} = ⊤ := by
  rw [eq_top_iff]
  have hreg := henneberg11Surface_regular_spans_R4_of_im_ne_zero him
  rw [eq_top_iff] at hreg
  intro x hx
  refine Submodule.span_mono ?_ (hreg hx)
  rintro y ⟨p, hp0, _, rfl⟩; exact ⟨p, hp0, rfl⟩

/-- **Exact 4D-span characterization for $\mathcal{H}_{(1,1)}$.** The regular immersion locus
(`ω ≠ 0`, `ω⁴ ≠ 1`) of `henneberg11Surface lam` spans `ℝ⁴` if and only if `Im(λ) ≠ 0`. -/
theorem henneberg11Surface_regular_spans_R4_iff (lam : ℂ) :
    Submodule.span ℝ {x : ℝ⁴ | ∃ p : ℝ²,
      r2ToComplex p ≠ 0 ∧ r2ToComplex p ^ 4 ≠ 1 ∧ henneberg11Surface lam p = x} = ⊤ ↔
      lam.im ≠ 0 := by
  refine ⟨fun htop him ↦ ?_, henneberg11Surface_regular_spans_R4_of_im_ne_zero⟩
  have hreal : lam = (lam.re : ℂ) := by apply Complex.ext <;> simp [him]
  let W : Submodule ℝ ℝ⁴ :=
    { carrier := {x : ℝ⁴ | x 3 = lam.re * x 2}
      add_mem' := fun {a b} ha hb ↦ by
        change a 3 + b 3 = lam.re * (a 2 + b 2)
        have ha' : a 3 = lam.re * a 2 := ha; have hb' : b 3 = lam.re * b 2 := hb; linarith
      zero_mem' := by change (0 : ℝ) = lam.re * 0; ring
      smul_mem' := fun c {a} ha ↦ by
        change c * a 3 = lam.re * (c * a 2)
        have ha' : a 3 = lam.re * a 2 := ha; linear_combination c * ha' }
  have hle : Submodule.span ℝ {x : ℝ⁴ | ∃ p : ℝ²,
      r2ToComplex p ≠ 0 ∧ r2ToComplex p ^ 4 ≠ 1 ∧ henneberg11Surface lam p = x} ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨p, _, _, rfl⟩
    have hp : p = !₂[p 0, p 1] := by ext i; fin_cases i <;> rfl
    change henneberg11Surface lam p 3 = lam.re * henneberg11Surface lam p 2
    rw [hreal, hp]; exact henneberg11RealLamParam_three_eq_mul_two lam.re (p 0) (p 1)
  have hmem : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈ W := by
    rw [htop] at hle; exact hle Submodule.mem_top
  change (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 3 =
    lam.re * (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 2 at hmem
  simp [EuclideanSpace.single] at hmem

/-- **Case 2.2 (`λ ∈ ℝ`, non-spanning regular locus).**
For every real `λ ∈ ℝ` (including `λ ≠ 0`), the regular immersion locus (`ω ≠ 0`, `ω⁴ ≠ 1`) of
`henneberg11Surface (λ : ℂ)` does not span `ℝ⁴` (`Henneberg_arXiv_corrected.tex`, lines 558–565). -/
theorem not_henneberg11Surface_real_spans_R4 (lam : ℝ) :
    Submodule.span ℝ {x : ℝ⁴ | ∃ p : ℝ²,
      r2ToComplex p ≠ 0 ∧ r2ToComplex p ^ 4 ≠ 1 ∧
      henneberg11Surface (lam : ℂ) p = x} ≠ ⊤ := by
  rw [ne_eq, henneberg11Surface_regular_spans_R4_iff (lam : ℂ)]; simp

/-- **Conformal metric factor of $\mathcal{H}_{(1,1)}$ for arbitrary `λ ∈ ℂ`.** For any `λ : ℂ`
and `p` with `w = r2ToComplex p ≠ 0`, `⟪∂₀X(p), ∂₀X(p)⟫` equals
`(1 / 4) * ‖2 * (1 - w⁻⁴)‖² * (1 + 2‖w‖² + 2‖λ w‖² + ‖w² + (λ w)²‖²)`
(`Henneberg_arXiv_corrected.tex`, lines 482–486). -/
theorem henneberg11_metric_factor (lam : ℂ) {p : ℝ²} (hp0 : r2ToComplex p ≠ 0) :
    ⟪paramTangent2D (henneberg11Surface lam) p 0,
      paramTangent2D (henneberg11Surface lam) p 0⟫ =
      (1 / 4) * ‖2 * (1 - r2ToComplex p ^ (-4 : ℤ))‖ ^ 2 *
        (1 + 2 * ‖r2ToComplex p‖ ^ 2 + 2 * ‖lam * r2ToComplex p‖ ^ 2 +
          ‖r2ToComplex p ^ 2 + (lam * r2ToComplex p) ^ 2‖ ^ 2) := by
  have hsurf_eq : henneberg11Surface lam =
      complexCurveRealPart (hennebergGeneralCurve 1 1 lam 0) :=
    funext fun q ↦ henneberg11Surface_eq_generalSurface lam q
  rw [hsurf_eq]
  obtain ⟨_, hnorm⟩ := isConformalAt2D_complexCurveRealPart_of_null
    (hasDerivAt_hennebergGeneralCurve odd_one odd_one lam 0 hp0)
    (weierstrassFourForm_null _ _ _)
  rw [hnorm, weierstrassFourForm_norm_sq, ← henneberg11Data_eq_generalData lam hp0]
  simp only [henneberg11Data]; ring

/-- **Case 2 (conformal metric factor for real `λ`).** For real `λ : ℝ` and `p` with
`w = r2ToComplex p ≠ 0`, the conformal factor `⟪∂₀X(p), ∂₀X(p)⟫` of `henneberg11Surface (λ : ℂ)`
equals `(1 / 4) * ‖2 * (1 - w⁻⁴)‖² * (1 + (1 + λ²) * ‖w‖²)²`
(`Henneberg_arXiv_corrected.tex`, lines 470–472). -/
theorem henneberg11_real_metric_factor (lam : ℝ) {p : ℝ²} (hp0 : r2ToComplex p ≠ 0) :
    ⟪paramTangent2D (henneberg11Surface (lam : ℂ)) p 0,
      paramTangent2D (henneberg11Surface (lam : ℂ)) p 0⟫ =
      (1 / 4) * ‖2 * (1 - r2ToComplex p ^ (-4 : ℤ))‖ ^ 2 *
        (1 + (1 + lam ^ 2) * ‖r2ToComplex p‖ ^ 2) ^ 2 := by
  rw [henneberg11_metric_factor (lam : ℂ) hp0]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  set r : ℝ := ‖r2ToComplex p‖; have hsq_abs : |lam| ^ 2 = lam ^ 2 := sq_abs lam
  have hsum : ‖r2ToComplex p ^ 2 + ((lam : ℂ) * r2ToComplex p) ^ 2‖ ^ 2 =
      (1 + lam ^ 2) ^ 2 * r ^ 4 := by
    have hfac : r2ToComplex p ^ 2 + ((lam : ℂ) * r2ToComplex p) ^ 2 =
        ((1 + lam ^ 2 : ℝ) : ℂ) * r2ToComplex p ^ 2 := by push_cast; ring
    rw [hfac, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hsum]; simp only [mul_pow, hsq_abs]; ring

end CasesTwoOneAndTwoTwo

end Papers.arxiv_2512_07852
