module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Askin Altinoklu, Leila Musavian,
"Lorentzian-Constrained Holographic Beamforming Optimization in Multi-user Networks with
Dynamic Metasurface Antennas", arXiv:2505.08356 (v2), https://arxiv.org/abs/2505.08356
(DOI: 10.1109/TWC.2026.3651852; IEEE Trans. Wireless Communication., vol. 25,
pp. 10225-10240, 2026). Original paper copyright (c) 2025 Askin Altinoklu, Leila Musavian,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2505_08356.SystemModel

/-!
# Generalized Method for Lorentzian-Constrained Holography (GMLCH)

This module formalizes the Generalized Method for Lorentzian-Constrained Holography (GMLCH) and
its three canonical special cases—LCPH, LCEH, and LCUSH—from Section III-B and Section IV-A of
Altinoklu and Musavian (2025).

Given an ideal (unconstrained) DMA weight $q_n^\star = |q_n^\star| e^{j\phi_n^\star}$ from the
semidefinite relaxation stage, GMLCH normalizes the weight to unit modulus
$\hat{q}_n^\star = e^{j\phi_n^\star} = \cos(\phi_n^\star) + j\sin(\phi_n^\star)$ and intersects
the ray from a prescribed mapping center $(x_{\mathrm{c}}, y_{\mathrm{c}})$ toward
$\hat{q}_n^\star$ with the Lorentzian resonance circle
$\mathbb{Q} = \{(j + e^{j\phi})/2 : \phi \in [0, 2\pi]\}$.

## Main declarations

* `Papers.arxiv_2505_08356.polarIdealWeight`, `Papers.arxiv_2505_08356.unitIdealWeight`, and
  `Papers.arxiv_2505_08356.unitIdealWeight_arg_eq_div`: ideal weights (Eqs. (18)–(19)).
* `Papers.arxiv_2505_08356.paperGmlchLine` and
  `Papers.arxiv_2505_08356.paperGmlchLine_counterexample`: printed Eq. (20) line with
  $\sin(x_{\mathrm{c}})$ numerator error and counterexample.
* `Papers.arxiv_2505_08356.gmlchLine` and `Papers.arxiv_2505_08356.gmlchLineResidual`:
  repaired GMLCH line and 1D intersection objective (Eqs. (20), (22)).
* `Papers.arxiv_2505_08356.gmlchDiscriminant`, `Papers.arxiv_2505_08356.gmlchExitParam`,
  `Papers.arxiv_2505_08356.gmlchWeight`, `Papers.arxiv_2505_08356.gmlchPhase`, and
  `Papers.arxiv_2505_08356.gmlchOperator`: closed-form ray-circle intersection GMLCH operator
  (Eqs. (17), (22)–(23)) and Lorentzian feasibility `isLorentzianDmaWeights_gmlchOperator`.
* `norm_unitIdealWeight_sub_gmlchWeight_le_of_ray_mem_lorentzianCircle`,
  `norm_unitIdealWeight_sub_gmlchWeight_lt_of_ray_mem_lorentzianCircle_of_ne`,
  `Papers.arxiv_2505_08356.gmlchOppositeRoot_mem_lorentzianCircle`, and
  `Papers.arxiv_2505_08356.norm_unitIdealWeight_sub_gmlchWeight_le_opposite`: nearer-intersection
  optimality of `gmlchWeight` along the GMLCH ray/line (`Figure2a.pdf`, `main.tex:415`) and
  comparison against the opposite quadratic intersection root.
* `Papers.arxiv_2505_08356.lcphWeight`, `Papers.arxiv_2505_08356.lcehProjection`,
  `Papers.arxiv_2505_08356.lcehWeight`, `Papers.arxiv_2505_08356.lcushWeight`, and bridges
  `gmlchWeight_zero_zero`, `gmlchWeight_zero_half`, `gmlchWeight_zero_one`: canonical special
  cases at $(0, 0)$, $(0, 1/2)$, and $(0, 1)$.
* `Papers.arxiv_2505_08356.exists_gmlchOperator_witness_fin_two`: $2 \times 2$ non-vacuity
  witness.

## Source correspondence

* Section III-B, Eq. (17) & Section IV-A, Eq. (23):
  `Papers.arxiv_2505_08356.gmlchWeight`, `Papers.arxiv_2505_08356.gmlchOperator`,
  `Papers.arxiv_2505_08356.isLorentzianDmaWeights_gmlchOperator`.
* Section IV, Eqs. (18)–(19):
  `Papers.arxiv_2505_08356.polarIdealWeight`, `Papers.arxiv_2505_08356.unitIdealWeight`,
  `Papers.arxiv_2505_08356.unitIdealWeight_arg_eq_div`.
* Section IV-A, Eqs. (20)–(22),
  `Figure2a.pdf`, and `main.tex:415`:
  `Papers.arxiv_2505_08356.paperGmlchLine`, `Papers.arxiv_2505_08356.gmlchLine`,
  `Papers.arxiv_2505_08356.gmlchLineResidual`, `Papers.arxiv_2505_08356.gmlchPhase`,
  `Papers.arxiv_2505_08356.gmlchLineResidual_gmlchPhase_eq_zero`,
  `norm_unitIdealWeight_sub_gmlchWeight_le_of_ray_mem_lorentzianCircle`,
  `norm_unitIdealWeight_sub_gmlchWeight_lt_of_ray_mem_lorentzianCircle_of_ne`,
  `Papers.arxiv_2505_08356.gmlchOppositeRoot_mem_lorentzianCircle`, and
  `Papers.arxiv_2505_08356.norm_unitIdealWeight_sub_gmlchWeight_le_opposite`.
* Section IV-A1–3:
  `Papers.arxiv_2505_08356.lcphWeight`, `Papers.arxiv_2505_08356.gmlchWeight_zero_zero`,
  `Papers.arxiv_2505_08356.lcehWeight`, `Papers.arxiv_2505_08356.gmlchWeight_zero_half`,
  `Papers.arxiv_2505_08356.lcushWeight`, `Papers.arxiv_2505_08356.gmlchWeight_zero_one`.

## Formalization Notes

* Section IV-A, Equation (20) (`\label{eq:26}`, lines 398–406 of `main.tex`): The paper states
  that $l_n(x)$ passes through $\hat{q}_n^\star = \cos(\phi_n^\star) + j\sin(\phi_n^\star)$ and
  $(x_{\mathrm{c}}, y_{\mathrm{c}})$, but prints $\sin(x_{\mathrm{c}}) - y_{\mathrm{c}}$ in the
  slope numerator instead of $\sin(\phi_n^\star) - y_{\mathrm{c}}$. At
  $x = \cos(\phi_n^\star) \ne x_{\mathrm{c}}$, the printed formula evaluates to
  $\cos(\phi_n^\star) + j\sin(x_{\mathrm{c}})$
  (`Papers.arxiv_2505_08356.paperGmlchLine_at_cos`), failing whenever $\sin(\phi_n^\star) \ne
  \sin(x_{\mathrm{c}})$ (`Papers.arxiv_2505_08356.paperGmlchLine_ne_unitIdealWeight`,
  `Papers.arxiv_2505_08356.paperGmlchLine_counterexample`, via `cos_pi_div_four_ne_zero`).
  Replacing $\sin(x_{\mathrm{c}})$ by $\sin(\phi_n^\star)$ in `Papers.arxiv_2505_08356.gmlchLine`
  restores incidence (`Papers.arxiv_2505_08356.gmlchLine_at_center`,
  `Papers.arxiv_2505_08356.gmlchLine_at_ideal`).
-/

public section

namespace Papers.arxiv_2505_08356

/-! ### Polar and Unit-Modulus Ideal DMA Weights -/

/-- Polar representation $q_n^\star = |q_n^\star| e^{j\phi_n^\star}$ of an ideal DMA weight. -/
noncomputable def polarIdealWeight (amp φ : ℝ) : ℂ :=
  (amp : ℂ) * Complex.exp (Complex.I * (φ : ℂ))

/-- Unfolding lemma for `polarIdealWeight`. -/
theorem polarIdealWeight_def (amp φ : ℝ) :
    polarIdealWeight amp φ = (amp : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by rfl

/-- Real part of `polarIdealWeight`. -/
@[simp]
theorem polarIdealWeight_re (amp φ : ℝ) : (polarIdealWeight amp φ).re = amp * Real.cos φ := by
  rw [polarIdealWeight_def, mul_comm Complex.I]
  simp [Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `polarIdealWeight`. -/
@[simp]
theorem polarIdealWeight_im (amp φ : ℝ) : (polarIdealWeight amp φ).im = amp * Real.sin φ := by
  rw [polarIdealWeight_def, mul_comm Complex.I]
  simp [Complex.exp_ofReal_mul_I_im]

/-- Unit-modulus ideal DMA weight $\hat{q}_n^\star = e^{j\phi_n^\star}$. -/
noncomputable def unitIdealWeight (φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (φ : ℂ))

/-- Unfolding lemma for `unitIdealWeight`. -/
theorem unitIdealWeight_def (φ : ℝ) : unitIdealWeight φ = Complex.exp (Complex.I * (φ : ℂ)) := by
  rfl

/-- Real part of `unitIdealWeight φ`. -/
@[simp]
theorem unitIdealWeight_re (φ : ℝ) : (unitIdealWeight φ).re = Real.cos φ := by
  rw [unitIdealWeight_def, mul_comm Complex.I]
  simp [Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `unitIdealWeight φ`. -/
@[simp]
theorem unitIdealWeight_im (φ : ℝ) : (unitIdealWeight φ).im = Real.sin φ := by
  rw [unitIdealWeight_def, mul_comm Complex.I]
  simp [Complex.exp_ofReal_mul_I_im]

/-- Euler decomposition $\hat{q}_n^\star = \cos(\phi_n^\star) + j\sin(\phi_n^\star)$. -/
theorem unitIdealWeight_eq_cos_add_sin (φ : ℝ) :
    unitIdealWeight φ = (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
  apply Complex.ext
  · simp only [unitIdealWeight_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
  · simp only [unitIdealWeight_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- Every unit-modulus ideal weight lies on the complex unit circle. -/
@[simp]
theorem norm_unitIdealWeight (φ : ℝ) : ‖unitIdealWeight φ‖ = 1 := by
  rw [unitIdealWeight_def, Complex.norm_exp_I_mul_ofReal]

/-- The polar ideal weight factors as `amp * unitIdealWeight φ`. -/
theorem polarIdealWeight_eq_mul_unitIdealWeight (amp φ : ℝ) :
    polarIdealWeight amp φ = (amp : ℂ) * unitIdealWeight φ := by rfl

/-- The norm of `polarIdealWeight amp φ` is $|amp|$. -/
theorem norm_polarIdealWeight (amp φ : ℝ) : ‖polarIdealWeight amp φ‖ = |amp| := by
  rw [polarIdealWeight_eq_mul_unitIdealWeight, norm_mul, norm_unitIdealWeight, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- No unit-modulus ideal weight equals the Lorentzian center $j/2$. -/
theorem unitIdealWeight_ne_lorentzianCenter (φStar : ℝ) :
    unitIdealWeight φStar ≠ Complex.I / 2 := by
  intro h
  have hnorm : ‖unitIdealWeight φStar‖ = ‖Complex.I / 2‖ := congrArg Norm.norm h
  rw [norm_unitIdealWeight, norm_div, Complex.norm_I, Complex.norm_two] at hnorm
  norm_num at hnorm

/-- Normalizing a nonzero complex weight $q \ne 0$ by its norm gives `unitIdealWeight q.arg`. -/
theorem unitIdealWeight_arg_eq_div {q : ℂ} (hq : q ≠ 0) :
    unitIdealWeight (Complex.arg q) = q / (‖q‖ : ℂ) := by
  have hnorm : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq)
  rw [unitIdealWeight_def, eq_div_iff hnorm, mul_comm, mul_comm Complex.I (Complex.arg q : ℂ)]
  exact Complex.norm_mul_exp_arg_mul_I q

/-! ### GMLCH Line Equation, Source Typo Counterexample, and Repaired Line -/

/-- The verbatim printed GMLCH line formula from Eq. (20), containing
$\sin(x_{\mathrm{c}})$ in place of $\sin(\phi_n^\star)$ in the slope numerator. -/
noncomputable def paperGmlchLine (xc yc φStar x : ℝ) : ℂ :=
  (x : ℂ) +
    Complex.I * (((Real.sin xc - yc) / (Real.cos φStar - xc) * (x - xc) + yc : ℝ) : ℂ)

/-- Unfolding lemma for `paperGmlchLine`. -/
theorem paperGmlchLine_def (xc yc φStar x : ℝ) :
    paperGmlchLine xc yc φStar x =
      (x : ℂ) +
        Complex.I *
          (((Real.sin xc - yc) / (Real.cos φStar - xc) * (x - xc) + yc : ℝ) : ℂ) := by rfl

/-- Real part of `paperGmlchLine`. -/
@[simp]
theorem paperGmlchLine_re (xc yc φStar x : ℝ) : (paperGmlchLine xc yc φStar x).re = x := by
  simp only [paperGmlchLine_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]

/-- Imaginary part of `paperGmlchLine`. -/
@[simp]
theorem paperGmlchLine_im (xc yc φStar x : ℝ) :
    (paperGmlchLine xc yc φStar x).im =
      (Real.sin xc - yc) / (Real.cos φStar - xc) * (x - xc) + yc := by
  simp only [paperGmlchLine_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- At $x = \cos(\phi_n^\star) \ne x_{\mathrm{c}}$, `paperGmlchLine` evaluates to
$\cos(\phi_n^\star) + j\sin(x_{\mathrm{c}})$. -/
theorem paperGmlchLine_at_cos {xc yc φStar : ℝ} (h : Real.cos φStar ≠ xc) :
    paperGmlchLine xc yc φStar (Real.cos φStar) =
      (Real.cos φStar : ℂ) + Complex.I * (Real.sin xc : ℂ) := by
  have hsub : Real.cos φStar - xc ≠ 0 := sub_ne_zero.mpr h
  apply Complex.ext
  · simp only [paperGmlchLine_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
  · simp only [paperGmlchLine_im, div_mul_cancel₀ _ hsub, sub_add_cancel, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add]

/-- Whenever $\cos(\phi_n^\star) \ne x_{\mathrm{c}}$ and $\sin(\phi_n^\star) \ne
\sin(x_{\mathrm{c}})$, `paperGmlchLine` misses $\hat{q}_n^\star$. -/
theorem paperGmlchLine_ne_unitIdealWeight {xc yc φStar : ℝ}
    (hcos : Real.cos φStar ≠ xc) (hsin : Real.sin φStar ≠ Real.sin xc) :
    paperGmlchLine xc yc φStar (unitIdealWeight φStar).re ≠ unitIdealWeight φStar := by
  rw [unitIdealWeight_re, paperGmlchLine_at_cos hcos]
  intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, one_mul, zero_add, unitIdealWeight_im] at him
  exact hsin him.symm

/-- Nonvanishing of $\cos(\pi / 4)$. -/
theorem cos_pi_div_four_ne_zero : Real.cos (Real.pi / 4) ≠ 0 := by
  rw [Real.cos_pi_div_four]; positivity

/-- Counterexample for all canonical mapping centers $(0, y_{\mathrm{c}})$ at $\phi^\star =
\pi/4$: `paperGmlchLine` misses $\hat{q}^\star = e^{j\pi/4}$. -/
theorem paperGmlchLine_counterexample (yc : ℝ) :
    paperGmlchLine 0 yc (Real.pi / 4) (unitIdealWeight (Real.pi / 4)).re ≠
      unitIdealWeight (Real.pi / 4) := by
  apply paperGmlchLine_ne_unitIdealWeight cos_pi_div_four_ne_zero
  rw [Real.sin_pi_div_four, Real.sin_zero]; positivity

/-- Corrected GMLCH line equation through $(x_{\mathrm{c}}, y_{\mathrm{c}})$ and
$\hat{q}_n^\star = \cos(\phi_n^\star) + j\sin(\phi_n^\star)$. -/
noncomputable def gmlchLine (xc yc φStar x : ℝ) : ℂ :=
  (x : ℂ) +
    Complex.I * (((Real.sin φStar - yc) / (Real.cos φStar - xc) * (x - xc) + yc : ℝ) : ℂ)

/-- Unfolding lemma for `gmlchLine`. -/
theorem gmlchLine_def (xc yc φStar x : ℝ) :
    gmlchLine xc yc φStar x =
      (x : ℂ) +
        Complex.I *
          (((Real.sin φStar - yc) / (Real.cos φStar - xc) * (x - xc) + yc : ℝ) : ℂ) := by rfl

/-- Real part of `gmlchLine`. -/
@[simp]
theorem gmlchLine_re (xc yc φStar x : ℝ) : (gmlchLine xc yc φStar x).re = x := by
  simp only [gmlchLine_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]

/-- Imaginary part of `gmlchLine`. -/
@[simp]
theorem gmlchLine_im (xc yc φStar x : ℝ) :
    (gmlchLine xc yc φStar x).im =
      (Real.sin φStar - yc) / (Real.cos φStar - xc) * (x - xc) + yc := by
  simp only [gmlchLine_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- The GMLCH line passes through $(x_{\mathrm{c}}, y_{\mathrm{c}})$ at $x = x_{\mathrm{c}}$. -/
theorem gmlchLine_at_center (xc yc φStar : ℝ) :
    gmlchLine xc yc φStar xc = (xc : ℂ) + Complex.I * (yc : ℂ) := by
  apply Complex.ext <;> simp

/-- When $\cos(\phi_n^\star) \ne x_{\mathrm{c}}$, `gmlchLine` passes through $\hat{q}_n^\star$
at $x = \cos(\phi_n^\star)$. -/
theorem gmlchLine_at_ideal {xc yc φStar : ℝ} (hcos : Real.cos φStar ≠ xc) :
    gmlchLine xc yc φStar (Real.cos φStar) = unitIdealWeight φStar := by
  have hsub : Real.cos φStar - xc ≠ 0 := sub_ne_zero.mpr hcos
  apply Complex.ext
  · simp
  · simp [div_mul_cancel₀ _ hsub]

/-- Parametric affine-combination identity for `gmlchLine`. -/
theorem gmlchLine_affine_combo (xc yc φStar t : ℝ) (hcos : Real.cos φStar ≠ xc) :
    gmlchLine xc yc φStar (xc + t * (Real.cos φStar - xc)) =
      ((1 - t : ℝ) : ℂ) * ((xc : ℂ) + Complex.I * (yc : ℂ)) +
        (t : ℂ) * unitIdealWeight φStar := by
  have hsub : Real.cos φStar - xc ≠ 0 := sub_ne_zero.mpr hcos
  apply Complex.ext
  · simp only [gmlchLine_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
      unitIdealWeight_re, unitIdealWeight_im]
    ring
  · simp only [gmlchLine_im, add_sub_cancel_left, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, unitIdealWeight_re, unitIdealWeight_im]
    field_simp [hsub]; ring

/-- The 1D GMLCH line-intersection residual $\|f(\phi) - l_n(\mathrm{Re}(f(\phi)))\|$. -/
noncomputable def gmlchLineResidual (xc yc φStar φ : ℝ) : ℝ :=
  ‖lorentzianMap φ - gmlchLine xc yc φStar (lorentzianMap φ).re‖

/-- Unfolding lemma for `gmlchLineResidual`. -/
theorem gmlchLineResidual_def (xc yc φStar φ : ℝ) :
    gmlchLineResidual xc yc φStar φ =
      ‖lorentzianMap φ - gmlchLine xc yc φStar (lorentzianMap φ).re‖ := by rfl

/-- The GMLCH line residual is always nonnegative. -/
theorem gmlchLineResidual_nonneg (xc yc φStar φ : ℝ) :
    0 ≤ gmlchLineResidual xc yc φStar φ := norm_nonneg _

/-- The GMLCH line residual vanishes iff `lorentzianMap φ` lies on `gmlchLine`. -/
theorem gmlchLineResidual_eq_zero_iff (xc yc φStar φ : ℝ) :
    gmlchLineResidual xc yc φStar φ = 0 ↔
      lorentzianMap φ = gmlchLine xc yc φStar (lorentzianMap φ).re := by
  rw [gmlchLineResidual_def, norm_eq_zero, sub_eq_zero]

/-! ### Radial Euclidean Projection onto the Lorentzian Circle -/

/-- Radial Euclidean projection of $z \in \mathbb{C}$ onto the Lorentzian circle $\mathbb{Q}$
centered at $j/2$ with radius $1/2$. -/
noncomputable def lcehProjection (z : ℂ) : ℂ :=
  Complex.I / 2 + (1 / 2 : ℂ) * ((z - Complex.I / 2) / (‖z - Complex.I / 2‖ : ℂ))

/-- Unfolding lemma for `lcehProjection`. -/
theorem lcehProjection_def (z : ℂ) :
    lcehProjection z =
      Complex.I / 2 + (1 / 2 : ℂ) * ((z - Complex.I / 2) / (‖z - Complex.I / 2‖ : ℂ)) := by rfl

/-- Every point $z \ne j/2$ projects via `lcehProjection` to distance $1/2$ from $j/2$. -/
theorem norm_lcehProjection_sub_center {z : ℂ} (hz : z ≠ Complex.I / 2) :
    ‖lcehProjection z - Complex.I / 2‖ = 1 / 2 := by
  have hnorm : ‖z - Complex.I / 2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  rw [lcehProjection_def, add_sub_cancel_left, norm_mul, norm_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self hnorm]
  norm_num

/-- For any $z \ne j/2$, `lcehProjection z = lorentzianMap (Complex.arg (z - j/2))`. -/
theorem lcehProjection_eq_lorentzianMap_arg {z : ℂ} (hz : z ≠ Complex.I / 2) :
    lcehProjection z = lorentzianMap (Complex.arg (z - Complex.I / 2)) := by
  have hnorm : (‖z - Complex.I / 2‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  have hpolar :
      (z - Complex.I / 2) / (‖z - Complex.I / 2‖ : ℂ) =
        Complex.exp (Complex.I * (Complex.arg (z - Complex.I / 2) : ℂ)) := by
    rw [div_eq_iff hnorm, mul_comm, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  rw [lcehProjection_def, hpolar, lorentzianMap_def]; ring

/-- For any $z \ne j/2$, `lcehProjection z` lies on the Lorentzian circle $\mathbb{Q}$. -/
theorem lcehProjection_mem_lorentzianCircle {z : ℂ} (hz : z ≠ Complex.I / 2) :
    lcehProjection z ∈ lorentzianCircle := by
  rw [lcehProjection_eq_lorentzianMap_arg hz]; exact lorentzianMap_mem_lorentzianCircle _

/-- The Euclidean distance between $z \ne j/2$ and `lcehProjection z` is $|\|z - j/2\| - 1/2|$. -/
theorem norm_sub_lcehProjection {z : ℂ} (hz : z ≠ Complex.I / 2) :
    ‖z - lcehProjection z‖ = |‖z - Complex.I / 2‖ - 1 / 2| := by
  have hnorm_pos : 0 < ‖z - Complex.I / 2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hnorm_c : (‖z - Complex.I / 2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hfactor :
      z - lcehProjection z =
        (((‖z - Complex.I / 2‖ - 1 / 2) / ‖z - Complex.I / 2‖ : ℝ) : ℂ) *
          (z - Complex.I / 2) := by
    rw [lcehProjection_def]; push_cast
    calc z - (Complex.I / 2 + 1 / 2 * ((z - Complex.I / 2) / (‖z - Complex.I / 2‖ : ℂ)))
        = (z - Complex.I / 2) * (1 - (1 / 2 : ℂ) / (‖z - Complex.I / 2‖ : ℂ)) := by ring
      _ = ((‖z - Complex.I / 2‖ : ℂ) - 1 / 2) / (‖z - Complex.I / 2‖ : ℂ) *
            (z - Complex.I / 2) := by rw [one_sub_div hnorm_c, mul_comm]
  rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hnorm_pos, div_mul_cancel₀ _ hnorm_pos.ne']

/-- Euclidean distance minimization of `lcehProjection` over the Lorentzian circle $\mathbb{Q}$. -/
theorem norm_sub_lcehProjection_le {z q : ℂ}
    (hz : z ≠ Complex.I / 2) (hq : q ∈ lorentzianCircle) :
    ‖z - lcehProjection z‖ ≤ ‖z - q‖ := by
  rw [norm_sub_lcehProjection hz, ← norm_sub_center_of_mem_lorentzianCircle hq]
  have hsub : (z - Complex.I / 2) - (q - Complex.I / 2) = z - q := by ring
  rw [← hsub]; exact abs_norm_sub_norm_le (z - Complex.I / 2) (q - Complex.I / 2)

/-! ### Closed-Form Geometric GMLCH Weight, Phase Selection, and Operator -/

/-- Discriminant $\Delta = b^2 - a c_0$ of the ray-circle intersection quadratic
$\|(c - j/2) + t(\hat{q}^\star - c)\|^2 = 1/4$. -/
noncomputable def gmlchDiscriminant (xc yc φStar : ℝ) : ℝ :=
  let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
  let u : ℂ := unitIdealWeight φStar - c
  let w : ℂ := c - Complex.I / 2
  (w.re * u.re + w.im * u.im) ^ 2 - Complex.normSq u * (Complex.normSq w - 1 / 4)

/-- Unfolding lemma for `gmlchDiscriminant`. -/
theorem gmlchDiscriminant_def (xc yc φStar : ℝ) :
    gmlchDiscriminant xc yc φStar =
      let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
      let u : ℂ := unitIdealWeight φStar - c
      let w : ℂ := c - Complex.I / 2
      (w.re * u.re + w.im * u.im) ^ 2 - Complex.normSq u * (Complex.normSq w - 1 / 4) := by rfl

/-- Exit parameter $t = (-b + \sqrt{\Delta}) / a$ where the ray $t \mapsto c + t(\hat{q}^\star -
c)$ exits the Lorentzian circle $\mathbb{Q}$. -/
noncomputable def gmlchExitParam (xc yc φStar : ℝ) : ℝ :=
  let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
  let u : ℂ := unitIdealWeight φStar - c
  let w : ℂ := c - Complex.I / 2
  (-(w.re * u.re + w.im * u.im) + Real.sqrt (gmlchDiscriminant xc yc φStar)) / Complex.normSq u

/-- Unfolding lemma for `gmlchExitParam`. -/
theorem gmlchExitParam_def (xc yc φStar : ℝ) :
    gmlchExitParam xc yc φStar =
      let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
      let u : ℂ := unitIdealWeight φStar - c
      let w : ℂ := c - Complex.I / 2
      (-(w.re * u.re + w.im * u.im) + Real.sqrt (gmlchDiscriminant xc yc φStar)) /
        Complex.normSq u := by rfl

/-- Closed-form GMLCH mapped weight $\mathcal{M}(\hat{q}_n^\star; x_{\mathrm{c}}, y_{\mathrm{c}})$
obtained by intersecting the ray from $c = x_{\mathrm{c}} + j y_{\mathrm{c}}$ toward
$\hat{q}_n^\star$ with $\mathbb{Q}$, returning $c$ when $c = \hat{q}_n^\star \in \mathbb{Q}$ and
falling back to `lcehProjection` outside the closed disk when no intersection exists. -/
noncomputable def gmlchWeight (xc yc φStar : ℝ) : ℂ :=
  let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
  let qHat : ℂ := unitIdealWeight φStar
  let u : ℂ := qHat - c
  let w : ℂ := c - Complex.I / 2
  let a : ℝ := Complex.normSq u
  let b : ℝ := w.re * u.re + w.im * u.im
  let c0 : ℝ := Complex.normSq w - 1 / 4
  let Δ : ℝ := b ^ 2 - a * c0
  if u ≠ 0 ∧ 0 ≤ Δ then
    c + (((-b + Real.sqrt Δ) / a : ℝ) : ℂ) * u
  else if ‖w‖ ≤ 1 / 2 then
    c
  else
    lcehProjection qHat

/-- Unfolding lemma for `gmlchWeight`. -/
theorem gmlchWeight_def (xc yc φStar : ℝ) :
    gmlchWeight xc yc φStar =
      let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
      let qHat : ℂ := unitIdealWeight φStar
      let u : ℂ := qHat - c
      let w : ℂ := c - Complex.I / 2
      let a : ℝ := Complex.normSq u
      let b : ℝ := w.re * u.re + w.im * u.im
      let c0 : ℝ := Complex.normSq w - 1 / 4
      let Δ : ℝ := b ^ 2 - a * c0
      if u ≠ 0 ∧ 0 ≤ Δ then
        c + (((-b + Real.sqrt Δ) / a : ℝ) : ℂ) * u
      else if ‖w‖ ≤ 1 / 2 then
        c
      else
        lcehProjection qHat := by rfl

private theorem normSq_ray_sub_lorentzianCenter (xc yc φStar t : ℝ) :
    let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
    let u : ℂ := unitIdealWeight φStar - c
    let w : ℂ := c - Complex.I / 2
    Complex.normSq ((c + (t : ℂ) * u) - Complex.I / 2) - 1 / 4 =
      Complex.normSq u * t ^ 2 + 2 * (w.re * u.re + w.im * u.im) * t +
        (Complex.normSq w - 1 / 4) := by
  dsimp only; rw [add_sub_right_comm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem half_le_norm_unitIdealWeight_sub_center (φStar : ℝ) :
    (1 / 2 : ℝ) ≤ ‖unitIdealWeight φStar - Complex.I / 2‖ := by
  have htri := norm_add_le (unitIdealWeight φStar - Complex.I / 2) (Complex.I / 2)
  rw [sub_add_cancel, norm_unitIdealWeight, norm_div, Complex.norm_I, Complex.norm_two] at htri
  linarith

/-- Whenever the mapping center lies in the closed Lorentzian disk $\|c - j/2\| \le 1/2$, the
ray-circle intersection discriminant is nonnegative. -/
theorem gmlchDiscriminant_nonneg (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2) :
    0 ≤ gmlchDiscriminant xc yc φStar := by
  rw [gmlchDiscriminant_def]; dsimp only
  set w : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ) - Complex.I / 2
  set u : ℂ := unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))
  have hc0 : Complex.normSq w - 1 / 4 ≤ 0 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hprod := mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg u) hc0
  nlinarith [sq_nonneg (w.re * u.re + w.im * u.im)]

/-- When $c$ lies in the closed Lorentzian disk and $\hat{q}_n^\star \ne c$, the ray-circle exit
parameter $t$ lies in $[0, 1]$. -/
theorem gmlchExitParam_mem_Icc (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ)) :
    gmlchExitParam xc yc φStar ∈ Set.Icc 0 1 := by
  have hΔ : 0 ≤ gmlchDiscriminant xc yc φStar := gmlchDiscriminant_nonneg xc yc φStar hc
  rw [gmlchExitParam_def]; dsimp only
  set c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
  set u : ℂ := unitIdealWeight φStar - c
  set w : ℂ := c - Complex.I / 2
  set a : ℝ := Complex.normSq u
  set b : ℝ := w.re * u.re + w.im * u.im
  set c0 : ℝ := Complex.normSq w - 1 / 4
  have ha : 0 < a := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hc0 : c0 ≤ 0 := by dsimp [c0]; rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hb2 : b ^ 2 ≤ gmlchDiscriminant xc yc φStar := by
    rw [gmlchDiscriminant_def]; dsimp only; change b ^ 2 ≤ b ^ 2 - a * c0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hc0]
  have hsqrt_ge : |b| ≤ Real.sqrt (gmlchDiscriminant xc yc φStar) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb2
  have hval1 : 0 ≤ a + 2 * b + c0 := by
    have hq := half_le_norm_unitIdealWeight_sub_center φStar
    have hq_sq : (1 / 4 : ℝ) ≤ Complex.normSq (unitIdealWeight φStar - Complex.I / 2) := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith
    have h1 := normSq_ray_sub_lorentzianCenter xc yc φStar 1; dsimp only at h1
    change Complex.normSq (c + ((1 : ℝ) : ℂ) * u - Complex.I / 2) - 1 / 4 =
      a * 1 ^ 2 + 2 * b * 1 + c0 at h1
    have hc1 : c + ((1 : ℝ) : ℂ) * u - Complex.I / 2 = unitIdealWeight φStar - Complex.I / 2 := by
      simp [u]
    rw [hc1] at h1; linarith
  have hab_pos : 0 < a + b := by linarith
  have hsq : gmlchDiscriminant xc yc φStar ≤ (a + b) ^ 2 := by
    rw [gmlchDiscriminant_def]; dsimp only; change b ^ 2 - a * c0 ≤ (a + b) ^ 2
    nlinarith [mul_nonneg ha.le hval1]
  have hsqrt_le : Real.sqrt (gmlchDiscriminant xc yc φStar) ≤ a + b :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hab_pos.le)
  exact ⟨div_nonneg (by linarith [le_abs_self b]) ha.le, (div_le_one ha).mpr (by linarith)⟩

/-- Nonnegativity of `gmlchExitParam` inside the closed Lorentzian disk. -/
theorem gmlchExitParam_nonneg (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ)) :
    0 ≤ gmlchExitParam xc yc φStar := (gmlchExitParam_mem_Icc xc yc φStar hc hne).1

/-- Upper bound `gmlchExitParam ≤ 1` inside the closed Lorentzian disk. -/
theorem gmlchExitParam_le_one (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ)) :
    gmlchExitParam xc yc φStar ≤ 1 := (gmlchExitParam_mem_Icc xc yc φStar hc hne).2

/-- Every mapped weight `gmlchWeight xc yc φStar` lies on the Lorentzian circle $\mathbb{Q}$
unconditionally. -/
theorem gmlchWeight_mem_lorentzianCircle (xc yc φStar : ℝ) :
    gmlchWeight xc yc φStar ∈ lorentzianCircle := by
  rw [gmlchWeight_def]; dsimp only
  set c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
  set qHat : ℂ := unitIdealWeight φStar
  set u : ℂ := qHat - c
  set w : ℂ := c - Complex.I / 2
  set a : ℝ := Complex.normSq u
  set b : ℝ := w.re * u.re + w.im * u.im
  set c0 : ℝ := Complex.normSq w - 1 / 4
  set Δ : ℝ := b ^ 2 - a * c0
  split_ifs with h1 h2
  · rcases h1 with ⟨hu, hΔ⟩
    have ha : 0 < a := Complex.normSq_pos.mpr hu
    set t : ℝ := (-b + Real.sqrt Δ) / a
    have hat : a * t + b = Real.sqrt Δ := by dsimp [t]; field_simp [ha.ne']; ring
    have hmul : a * (a * t ^ 2 + 2 * b * t + c0) = 0 := by
      have : a * (a * t ^ 2 + 2 * b * t + c0) = (a * t + b) ^ 2 - (b ^ 2 - a * c0) := by ring
      rw [this, hat, Real.sq_sqrt hΔ, sub_self]
    have hquad : a * t ^ 2 + 2 * b * t + c0 = 0 := (mul_eq_zero.mp hmul).resolve_left ha.ne'
    have hnsq := normSq_ray_sub_lorentzianCenter xc yc φStar t; dsimp only at hnsq
    change Complex.normSq (c + (t : ℂ) * u - Complex.I / 2) - 1 / 4 =
      a * t ^ 2 + 2 * b * t + c0 at hnsq
    rw [hquad] at hnsq
    have hnorm_sq : ‖c + (t : ℂ) * u - Complex.I / 2‖ ^ 2 = 1 / 4 := by
      rw [← Complex.normSq_eq_norm_sq]; linarith
    rw [mem_lorentzianCircle_iff_norm_sub_center]
    nlinarith [norm_nonneg (c + (t : ℂ) * u - Complex.I / 2)]
  · have hΔ : 0 ≤ Δ := gmlchDiscriminant_nonneg xc yc φStar h2
    have hu : u = 0 := by by_contra hne; exact h1 ⟨hne, hΔ⟩
    have hw : w + Complex.I / 2 = qHat := by
      dsimp [w]; rw [← (sub_eq_zero.mp hu).symm]; ring
    have htri := norm_add_le w (Complex.I / 2)
    rw [hw, norm_unitIdealWeight, norm_div, Complex.norm_I, Complex.norm_two] at htri
    rw [mem_lorentzianCircle_iff_norm_sub_center]
    exact le_antisymm h2 (by linarith)
  · exact lcehProjection_mem_lorentzianCircle (unitIdealWeight_ne_lorentzianCenter φStar)

/-- When $c$ lies in the closed Lorentzian disk and $\hat{q}_n^\star \ne c$, `gmlchWeight` equals
$(1 - t) c + t \hat{q}_n^\star$ for $t = \mathrm{gmlchExitParam}(x_{\mathrm{c}}, y_{\mathrm{c}},
\phi_n^\star)$. -/
theorem gmlchWeight_eq_affine_combo (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ)) :
    gmlchWeight xc yc φStar =
      ((1 - gmlchExitParam xc yc φStar : ℝ) : ℂ) * ((xc : ℂ) + Complex.I * (yc : ℂ)) +
        (gmlchExitParam xc yc φStar : ℂ) * unitIdealWeight φStar := by
  have hΔ : 0 ≤ gmlchDiscriminant xc yc φStar := gmlchDiscriminant_nonneg xc yc φStar hc
  have hu : unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ)) ≠ 0 := sub_ne_zero.mpr hne
  rw [gmlchWeight_def, gmlchExitParam_def, gmlchDiscriminant_def]; dsimp only
  rw [gmlchDiscriminant_def] at hΔ; dsimp only at hΔ
  split_ifs with h
  · push_cast; ring
  · exact False.elim (h ⟨hu, hΔ⟩)

/-- When $c \in \overline{B}(j/2, 1/2)$ and $\cos(\phi_n^\star) \ne x_{\mathrm{c}}$, `gmlchWeight`
lies on the GMLCH line `gmlchLine xc yc φStar`. -/
theorem gmlchWeight_on_gmlchLine (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hcos : Real.cos φStar ≠ xc) :
    gmlchWeight xc yc φStar = gmlchLine xc yc φStar (gmlchWeight xc yc φStar).re := by
  have hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ) := by
    intro heq; have hre := congrArg Complex.re heq
    simp only [unitIdealWeight_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self,
      add_zero] at hre
    exact hcos hre
  have hcombo := gmlchWeight_eq_affine_combo xc yc φStar hc hne
  have hre : (gmlchWeight xc yc φStar).re =
      xc + gmlchExitParam xc yc φStar * (Real.cos φStar - xc) := by
    rw [hcombo]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, unitIdealWeight_re,
      unitIdealWeight_im]
    ring
  rw [hre, gmlchLine_affine_combo xc yc φStar (gmlchExitParam xc yc φStar) hcos, ← hcombo]

/-- Vertical-line case ($\cos(\phi_n^\star) = x_{\mathrm{c}}$): when $c \in \overline{B}(j/2,
1/2)$, `gmlchWeight` preserves $\mathrm{Re}(q_n) = x_{\mathrm{c}}$. -/
theorem gmlchWeight_re_of_cos_eq (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hcos : Real.cos φStar = xc) :
    (gmlchWeight xc yc φStar).re = xc := by
  by_cases hne : unitIdealWeight φStar = (xc : ℂ) + Complex.I * (yc : ℂ)
  · rw [gmlchWeight_def]; dsimp only
    split_ifs with h1
    · exact False.elim (h1.1 (sub_eq_zero.mpr hne))
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
  · rw [gmlchWeight_eq_affine_combo xc yc φStar hc hne]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, unitIdealWeight_re,
      unitIdealWeight_im, hcos]
    ring

/-- Lorentzian oscillator phase $\phi_n \in [0, 2\pi]$ realizing `gmlchWeight xc yc φStar`. -/
noncomputable def gmlchPhase (xc yc φStar : ℝ) : ℝ :=
  let θ : ℝ := Complex.arg (2 * (gmlchWeight xc yc φStar - Complex.I / 2))
  if 0 ≤ θ then θ else θ + 2 * Real.pi

/-- Unfolding lemma for `gmlchPhase`. -/
theorem gmlchPhase_def (xc yc φStar : ℝ) :
    gmlchPhase xc yc φStar =
      let θ : ℝ := Complex.arg (2 * (gmlchWeight xc yc φStar - Complex.I / 2))
      if 0 ≤ θ then θ else θ + 2 * Real.pi := by rfl

/-- Every GMLCH mapped phase `gmlchPhase xc yc φStar` lies in $[0, 2\pi]$. -/
theorem gmlchPhase_mem_Icc (xc yc φStar : ℝ) :
    gmlchPhase xc yc φStar ∈ Set.Icc 0 (2 * Real.pi) := by
  rw [gmlchPhase_def]; dsimp only
  set θ : ℝ := Complex.arg (2 * (gmlchWeight xc yc φStar - Complex.I / 2))
  have hlow : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have hup : θ ≤ Real.pi := Complex.arg_le_pi _
  split_ifs with h <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Evaluating `lorentzianMap` at `gmlchPhase xc yc φStar` recovers `gmlchWeight xc yc φStar`. -/
theorem lorentzianMap_gmlchPhase (xc yc φStar : ℝ) :
    lorentzianMap (gmlchPhase xc yc φStar) = gmlchWeight xc yc φStar := by
  set q : ℂ := gmlchWeight xc yc φStar
  set θ : ℝ := Complex.arg (2 * (q - Complex.I / 2))
  have hnorm : ‖q - Complex.I / 2‖ = 1 / 2 :=
    norm_sub_center_of_mem_lorentzianCircle (gmlchWeight_mem_lorentzianCircle xc yc φStar)
  have hnorm2 : ‖2 * (q - Complex.I / 2)‖ = 1 := by
    rw [norm_mul, Complex.norm_two, hnorm]; norm_num
  have hpolar := Complex.norm_mul_exp_arg_mul_I (2 * (q - Complex.I / 2))
  rw [hnorm2, Complex.ofReal_one, one_mul] at hpolar
  have hbase : lorentzianMap θ = q := by
    rw [lorentzianMap_def, mul_comm Complex.I (θ : ℂ)]
    change (Complex.I + Complex.exp ((θ : ℂ) * Complex.I)) / 2 = q
    rw [hpolar]; ring
  rw [gmlchPhase_def]; dsimp only
  split_ifs with h
  · exact hbase
  · rw [lorentzianMap_add_two_pi, hbase]

/-- Whenever $c \in \overline{B}(j/2, 1/2)$ and $\cos(\phi_n^\star) \ne x_{\mathrm{c}}$,
`gmlchPhase xc yc φStar` achieves exact zero GMLCH line residual. -/
theorem gmlchLineResidual_gmlchPhase_eq_zero (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hcos : Real.cos φStar ≠ xc) :
    gmlchLineResidual xc yc φStar (gmlchPhase xc yc φStar) = 0 := by
  rw [gmlchLineResidual_eq_zero_iff, lorentzianMap_gmlchPhase]
  exact gmlchWeight_on_gmlchLine xc yc φStar hc hcos

/-- Global 1D minimization (Equation (22)): `gmlchPhase xc yc φStar` minimizes
`gmlchLineResidual` over all $\phi \in \mathbb{R}$. -/
theorem gmlchLineResidual_gmlchPhase_le (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hcos : Real.cos φStar ≠ xc) (φ : ℝ) :
    gmlchLineResidual xc yc φStar (gmlchPhase xc yc φStar) ≤
      gmlchLineResidual xc yc φStar φ := by
  rw [gmlchLineResidual_gmlchPhase_eq_zero xc yc φStar hc hcos]
  exact gmlchLineResidual_nonneg xc yc φStar φ

private theorem ray_param_le_gmlchExitParam {xc yc φStar t : ℝ}
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ))
    (hq : ((xc : ℂ) + Complex.I * (yc : ℂ)) +
      (t : ℂ) * (unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))) ∈
      lorentzianCircle) :
    t ≤ gmlchExitParam xc yc φStar := by
  let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
  let u : ℂ := unitIdealWeight φStar - c
  let w : ℂ := c - Complex.I / 2
  let a : ℝ := Complex.normSq u
  let b : ℝ := w.re * u.re + w.im * u.im
  let c0 : ℝ := Complex.normSq w - 1 / 4
  have ha : 0 < a := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hnorm : ‖(c + (t : ℂ) * u) - Complex.I / 2‖ = 1 / 2 :=
    norm_sub_center_of_mem_lorentzianCircle hq
  have hnsq_eq : Complex.normSq ((c + (t : ℂ) * u) - Complex.I / 2) - 1 / 4 = 0 := by
    rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hnsq := normSq_ray_sub_lorentzianCenter xc yc φStar t; dsimp only at hnsq
  change Complex.normSq ((c + (t : ℂ) * u) - Complex.I / 2) - 1 / 4 =
    a * t ^ 2 + 2 * b * t + c0 at hnsq
  rw [hnsq_eq] at hnsq
  have hsq : (a * t + b) ^ 2 = gmlchDiscriminant xc yc φStar := by
    rw [gmlchDiscriminant_def]; dsimp only
    change (a * t + b) ^ 2 = b ^ 2 - a * c0
    linear_combination -a * hnsq
  have hle_sqrt : a * t + b ≤ Real.sqrt (gmlchDiscriminant xc yc φStar) := by
    calc
      a * t + b ≤ |a * t + b| := le_abs_self _
      _ = Real.sqrt ((a * t + b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ = Real.sqrt (gmlchDiscriminant xc yc φStar) := by rw [hsq]
  rw [gmlchExitParam_def]; dsimp only
  change t ≤ (-b + Real.sqrt (gmlchDiscriminant xc yc φStar)) / a
  rw [le_div_iff₀ ha]
  linarith

private theorem norm_unitIdealWeight_sub_ray (xc yc φStar t : ℝ) :
    ‖unitIdealWeight φStar - (((xc : ℂ) + Complex.I * (yc : ℂ)) +
      (t : ℂ) * (unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))))‖ =
      |1 - t| * ‖unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))‖ := by
  let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
  let u : ℂ := unitIdealWeight φStar - c
  have hfact : unitIdealWeight φStar - (c + (t : ℂ) * u) = ((1 - t : ℝ) : ℂ) * u := by
    push_cast; dsimp [u]; ring
  rw [hfact, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- When $c \in \overline{B}(j/2, 1/2)$ and $\hat{q}_n^\star \ne c$, `gmlchWeight` lies on the
ray $t \mapsto c + t(\hat{q}_n^\star - c)$ at $t = \mathrm{gmlchExitParam}(x_{\mathrm{c}},
y_{\mathrm{c}}, \phi_n^\star)$. -/
theorem gmlchWeight_eq_ray (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ)) :
    gmlchWeight xc yc φStar =
      ((xc : ℂ) + Complex.I * (yc : ℂ)) +
        (gmlchExitParam xc yc φStar : ℂ) *
          (unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))) := by
  rw [gmlchWeight_eq_affine_combo xc yc φStar hc hne]
  push_cast; ring

/-- Distance from $\hat{q}_n^\star$ to `gmlchWeight xc yc φStar` inside $\overline{B}(j/2, 1/2)$
when $\hat{q}_n^\star \ne c$. -/
theorem norm_unitIdealWeight_sub_gmlchWeight_eq (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ)) :
    ‖unitIdealWeight φStar - gmlchWeight xc yc φStar‖ =
      (1 - gmlchExitParam xc yc φStar) *
        ‖unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))‖ := by
  rw [gmlchWeight_eq_ray xc yc φStar hc hne, norm_unitIdealWeight_sub_ray,
    abs_of_nonneg (sub_nonneg.mpr (gmlchExitParam_le_one xc yc φStar hc hne))]

/-- **Nearer-intersection optimality along the GMLCH line (`Figure2a.pdf`, `main.tex:415`)**: for
$c = x_{\mathrm{c}} + j y_{\mathrm{c}} \in \overline{B}(j/2, 1/2)$ with $\hat{q}_n^\star \ne c$,
`gmlchWeight xc yc φStar` minimizes distance to $\hat{q}_n^\star$ among all points $q = c +
t(\hat{q}_n^\star - c)$ where the GMLCH line intersects `lorentzianCircle`. -/
theorem norm_unitIdealWeight_sub_gmlchWeight_le_of_ray_mem_lorentzianCircle
    (xc yc φStar : ℝ) {q : ℂ}
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ))
    (hq_line : ∃ t : ℝ, q = ((xc : ℂ) + Complex.I * (yc : ℂ)) +
      (t : ℂ) * (unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))))
    (hq_mem : q ∈ lorentzianCircle) :
    ‖unitIdealWeight φStar - gmlchWeight xc yc φStar‖ ≤ ‖unitIdealWeight φStar - q‖ := by
  rcases hq_line with ⟨t, rfl⟩
  have ht_le : t ≤ gmlchExitParam xc yc φStar := ray_param_le_gmlchExitParam hne hq_mem
  have htStar_le : gmlchExitParam xc yc φStar ≤ 1 := gmlchExitParam_le_one xc yc φStar hc hne
  rw [norm_unitIdealWeight_sub_gmlchWeight_eq xc yc φStar hc hne, norm_unitIdealWeight_sub_ray]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (by linarith : 1 - gmlchExitParam xc yc φStar ≤ 1 - t).trans (le_abs_self _)

/-- **Strict nearer-intersection optimality along the GMLCH line (`Figure2a.pdf`,
`main.tex:415`)**: under the hypotheses of
`norm_unitIdealWeight_sub_gmlchWeight_le_of_ray_mem_lorentzianCircle`, any distinct intersection
point $q \ne \mathrm{gmlchWeight}(x_{\mathrm{c}}, y_{\mathrm{c}}, \phi_n^\star)$ is strictly
farther from $\hat{q}_n^\star$. -/
theorem norm_unitIdealWeight_sub_gmlchWeight_lt_of_ray_mem_lorentzianCircle_of_ne
    (xc yc φStar : ℝ) {q : ℂ}
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ))
    (hq_line : ∃ t : ℝ, q = ((xc : ℂ) + Complex.I * (yc : ℂ)) +
      (t : ℂ) * (unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))))
    (hq_mem : q ∈ lorentzianCircle)
    (hq_ne : q ≠ gmlchWeight xc yc φStar) :
    ‖unitIdealWeight φStar - gmlchWeight xc yc φStar‖ < ‖unitIdealWeight φStar - q‖ := by
  rcases hq_line with ⟨t, rfl⟩
  have ht_le : t ≤ gmlchExitParam xc yc φStar := ray_param_le_gmlchExitParam hne hq_mem
  have ht_ne : t ≠ gmlchExitParam xc yc φStar := by
    intro heq
    apply hq_ne
    rw [heq, gmlchWeight_eq_ray xc yc φStar hc hne]
  have ht_lt : t < gmlchExitParam xc yc φStar := lt_of_le_of_ne ht_le ht_ne
  have hnorm_pos : 0 < ‖unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [norm_unitIdealWeight_sub_gmlchWeight_eq xc yc φStar hc hne, norm_unitIdealWeight_sub_ray]
  refine mul_lt_mul_of_pos_right ?_ hnorm_pos
  exact (by linarith : 1 - gmlchExitParam xc yc φStar < 1 - t).trans_le (le_abs_self _)

/-- Whenever $u = \hat{q}_n^\star - c \ne 0$ and $\Delta \ge 0$, the opposite quadratic
intersection root $c + \frac{-b - \sqrt{\Delta}}{a}(\hat{q}_n^\star - c)$ also lies on
`lorentzianCircle`. -/
theorem gmlchOppositeRoot_mem_lorentzianCircle (xc yc φStar : ℝ)
    (hu : unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ)) ≠ 0)
    (hΔ : 0 ≤ gmlchDiscriminant xc yc φStar) :
    let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
    let u : ℂ := unitIdealWeight φStar - c
    let w : ℂ := c - Complex.I / 2
    let a : ℝ := Complex.normSq u
    let b : ℝ := w.re * u.re + w.im * u.im
    let Δ : ℝ := b ^ 2 - a * (Complex.normSq w - 1 / 4)
    c + (((-b - Real.sqrt Δ) / a : ℝ) : ℂ) * u ∈ lorentzianCircle := by
  dsimp only
  have ha : 0 < Complex.normSq (unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))) :=
    Complex.normSq_pos.mpr hu
  set c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
  set u : ℂ := unitIdealWeight φStar - c
  set w : ℂ := c - Complex.I / 2
  set a : ℝ := Complex.normSq u
  set b : ℝ := w.re * u.re + w.im * u.im
  set c0 : ℝ := Complex.normSq w - 1 / 4
  set Δ : ℝ := b ^ 2 - a * c0
  have hΔ' : 0 ≤ Δ := by
    rw [gmlchDiscriminant_def] at hΔ
    exact hΔ
  let t : ℝ := (-b - Real.sqrt Δ) / a
  have hat : a * t + b = -Real.sqrt Δ := by
    dsimp [t]; field_simp [ha.ne']; ring
  have hmul : a * (a * t ^ 2 + 2 * b * t + c0) = 0 := by
    have : a * (a * t ^ 2 + 2 * b * t + c0) = (a * t + b) ^ 2 - (b ^ 2 - a * c0) := by ring
    rw [this, hat, neg_sq, Real.sq_sqrt hΔ', sub_self]
  have hquad : a * t ^ 2 + 2 * b * t + c0 = 0 := (mul_eq_zero.mp hmul).resolve_left ha.ne'
  have hnsq := normSq_ray_sub_lorentzianCenter xc yc φStar t; dsimp only at hnsq
  change Complex.normSq (c + (t : ℂ) * u - Complex.I / 2) - 1 / 4 =
    a * t ^ 2 + 2 * b * t + c0 at hnsq
  rw [hquad] at hnsq
  have hnorm_sq : ‖c + (t : ℂ) * u - Complex.I / 2‖ ^ 2 = 1 / 4 := by
    rw [← Complex.normSq_eq_norm_sq]; linarith
  rw [mem_lorentzianCircle_iff_norm_sub_center]
  nlinarith [norm_nonneg (c + (t : ℂ) * u - Complex.I / 2)]

/-- **Opposite-root comparison**: inside $\overline{B}(j/2, 1/2)$ with $\hat{q}_n^\star \ne c$,
`gmlchWeight xc yc φStar` is no farther from $\hat{q}_n^\star$ than the opposite quadratic
intersection root $c + \frac{-b - \sqrt{\Delta}}{a}(\hat{q}_n^\star - c)$. -/
theorem norm_unitIdealWeight_sub_gmlchWeight_le_opposite (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ)) :
    let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
    let u : ℂ := unitIdealWeight φStar - c
    let w : ℂ := c - Complex.I / 2
    let a : ℝ := Complex.normSq u
    let b : ℝ := w.re * u.re + w.im * u.im
    let Δ : ℝ := b ^ 2 - a * (Complex.normSq w - 1 / 4)
    ‖unitIdealWeight φStar - gmlchWeight xc yc φStar‖ ≤
      ‖unitIdealWeight φStar - (c + (((-b - Real.sqrt Δ) / a : ℝ) : ℂ) * u)‖ := by
  dsimp only
  have hmem := gmlchOppositeRoot_mem_lorentzianCircle xc yc φStar (sub_ne_zero.mpr hne)
    (gmlchDiscriminant_nonneg xc yc φStar hc)
  dsimp only at hmem
  exact norm_unitIdealWeight_sub_gmlchWeight_le_of_ray_mem_lorentzianCircle xc yc φStar hc hne
    ⟨_, rfl⟩ hmem

private theorem ray_ne_gmlchWeight_of_lt {xc yc φStar t : ℝ}
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ))
    (ht : t < gmlchExitParam xc yc φStar) :
    ((xc : ℂ) + Complex.I * (yc : ℂ)) +
      (t : ℂ) * (unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))) ≠
      gmlchWeight xc yc φStar := by
  rw [gmlchWeight_eq_ray xc yc φStar hc hne]
  intro heq
  have h1 := add_left_cancel heq
  have h2 : ((t - gmlchExitParam xc yc φStar : ℝ) : ℂ) *
      (unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))) = 0 := by
    push_cast; rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp h2 with hzero | hu
  · rw [Complex.ofReal_eq_zero, sub_eq_zero] at hzero
    exact ht.ne hzero
  · exact sub_ne_zero.mpr hne hu

private theorem gmlchOppositeParam_lt_exitParam {xc yc φStar : ℝ}
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ))
    (hΔ : 0 < gmlchDiscriminant xc yc φStar) :
    let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
    let u : ℂ := unitIdealWeight φStar - c
    let w : ℂ := c - Complex.I / 2
    (-(w.re * u.re + w.im * u.im) - Real.sqrt (gmlchDiscriminant xc yc φStar)) /
      Complex.normSq u < gmlchExitParam xc yc φStar := by
  dsimp only
  have ha : 0 < Complex.normSq (unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hsqrt_pos : 0 < Real.sqrt (gmlchDiscriminant xc yc φStar) := Real.sqrt_pos.mpr hΔ
  rw [gmlchExitParam_def]; dsimp only
  exact div_lt_div_of_pos_right (by linarith) ha

/-- Whenever $\Delta > 0$ inside $\overline{B}(j/2, 1/2)$ with $\hat{q}_n^\star \ne c$,
`gmlchWeight xc yc φStar` is strictly closer to $\hat{q}_n^\star$ than the opposite quadratic
intersection root. -/
theorem norm_unitIdealWeight_sub_gmlchWeight_lt_opposite (xc yc φStar : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ))
    (hΔ : 0 < gmlchDiscriminant xc yc φStar) :
    let c : ℂ := (xc : ℂ) + Complex.I * (yc : ℂ)
    let u : ℂ := unitIdealWeight φStar - c
    let w : ℂ := c - Complex.I / 2
    ‖unitIdealWeight φStar - gmlchWeight xc yc φStar‖ <
      ‖unitIdealWeight φStar -
        (c + (((-(w.re * u.re + w.im * u.im) - Real.sqrt (gmlchDiscriminant xc yc φStar)) /
          Complex.normSq u : ℝ) : ℂ) * u)‖ := by
  dsimp only
  have hmem := gmlchOppositeRoot_mem_lorentzianCircle xc yc φStar (sub_ne_zero.mpr hne) hΔ.le
  dsimp only at hmem
  have ht_lt := gmlchOppositeParam_lt_exitParam hne hΔ
  rw [gmlchDiscriminant_def] at ht_lt
  dsimp only at ht_lt
  rw [gmlchDiscriminant_def]
  dsimp only
  exact norm_unitIdealWeight_sub_gmlchWeight_lt_of_ray_mem_lorentzianCircle_of_ne
    xc yc φStar hc hne ⟨_, rfl⟩ hmem (ray_ne_gmlchWeight_of_lt hc hne ht_lt)

/-- **Line-residual intersection optimality (`main.tex:415`)**: for $c \in \overline{B}(j/2, 1/2)$
and $\cos(\phi_n^\star) \ne x_{\mathrm{c}}$, `gmlchWeight xc yc φStar` is at least as close to
$\hat{q}_n^\star$ as any Lorentzian-circle point `lorentzianMap φ` solving
`gmlchLineResidual xc yc φStar φ = 0` (and strictly closer when distinct). -/
theorem norm_unitIdealWeight_sub_gmlchWeight_le_of_gmlchLineResidual_eq_zero
    (xc yc φStar φ : ℝ)
    (hc : ‖((xc : ℂ) + Complex.I * (yc : ℂ)) - Complex.I / 2‖ ≤ 1 / 2)
    (hcos : Real.cos φStar ≠ xc)
    (hres : gmlchLineResidual xc yc φStar φ = 0) :
    ‖unitIdealWeight φStar - gmlchWeight xc yc φStar‖ ≤
      ‖unitIdealWeight φStar - lorentzianMap φ‖ := by
  have hne : unitIdealWeight φStar ≠ (xc : ℂ) + Complex.I * (yc : ℂ) := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [unitIdealWeight_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self,
      add_zero] at hre
    exact hcos hre
  have hsub : Real.cos φStar - xc ≠ 0 := sub_ne_zero.mpr hcos
  let t : ℝ := ((lorentzianMap φ).re - xc) / (Real.cos φStar - xc)
  have hline : lorentzianMap φ = ((xc : ℂ) + Complex.I * (yc : ℂ)) +
      (t : ℂ) * (unitIdealWeight φStar - ((xc : ℂ) + Complex.I * (yc : ℂ))) := by
    have hre : xc + t * (Real.cos φStar - xc) = (lorentzianMap φ).re := by
      dsimp [t]; rw [div_mul_cancel₀ _ hsub]; ring
    have hcomb := gmlchLine_affine_combo xc yc φStar t hcos
    rw [hre, ← (gmlchLineResidual_eq_zero_iff xc yc φStar φ).mp hres] at hcomb
    rw [hcomb]; push_cast; ring
  exact norm_unitIdealWeight_sub_gmlchWeight_le_of_ray_mem_lorentzianCircle xc yc φStar hc hne
    ⟨t, hline⟩ (lorentzianMap_mem_lorentzianCircle φ)

/-- Elementwise GMLCH operator $\mathbf{q} = \mathcal{M}(\hat{\mathbf{q}}^\star; x_{\mathrm{c}},
y_{\mathrm{c}})$ via closed-form ray-circle intersection. -/
noncomputable def gmlchOperator {ι : Type*} (xc yc : ℝ) (φStar : ι → ℝ) : ι → ℂ :=
  fun n ↦ gmlchWeight xc yc (φStar n)

/-- Unfolding lemma for `gmlchOperator`. -/
theorem gmlchOperator_def {ι : Type*} (xc yc : ℝ) (φStar : ι → ℝ) :
    gmlchOperator xc yc φStar = fun n ↦ gmlchWeight xc yc (φStar n) := by rfl

/-- Entrywise evaluation of `gmlchOperator`. -/
@[simp]
theorem gmlchOperator_apply {ι : Type*} (xc yc : ℝ) (φStar : ι → ℝ) (n : ι) :
    gmlchOperator xc yc φStar n = gmlchWeight xc yc (φStar n) := by rfl

/-- Expressing `gmlchOperator` as `lorentzianMap` applied to `gmlchPhase`. -/
theorem gmlchOperator_eq_lorentzianMap_gmlchPhase {ι : Type*} (xc yc : ℝ) (φStar : ι → ℝ) :
    gmlchOperator xc yc φStar = fun n ↦ lorentzianMap (gmlchPhase xc yc (φStar n)) := by
  funext n; rw [gmlchOperator_apply, lorentzianMap_gmlchPhase]

/-- Every output entry of `gmlchOperator` lies on `lorentzianCircle`. -/
theorem gmlchOperator_mem_lorentzianCircle {ι : Type*} (xc yc : ℝ) (φStar : ι → ℝ) (n : ι) :
    gmlchOperator xc yc φStar n ∈ lorentzianCircle := by
  rw [gmlchOperator_apply]; exact gmlchWeight_mem_lorentzianCircle xc yc (φStar n)

/-- Applying `gmlchOperator` to any 2D ideal-phase array satisfies `IsLorentzianDmaWeights`. -/
theorem isLorentzianDmaWeights_gmlchOperator {Nr Nc : ℕ}
    (xc yc : ℝ) (φStar : Fin Nr × Fin Nc → ℝ) :
    IsLorentzianDmaWeights (fun i l ↦ gmlchOperator xc yc φStar (i, l)) := by
  rw [isLorentzianDmaWeights_iff]; intro i l
  exact gmlchOperator_mem_lorentzianCircle xc yc φStar (i, l)

/-! ### Canonical Case 1: Lorentzian-Constrained Phase Hologram (LCPH) -/

/-- Oscillator phase selection for LCPH with mapping center $(0, 0)$. -/
noncomputable def lcphPhase (φStar : ℝ) : ℝ :=
  if 0 ≤ Real.sin φStar then 2 * φStar - Real.pi / 2 else 3 * Real.pi / 2

/-- Unfolding lemma for `lcphPhase`. -/
theorem lcphPhase_def (φStar : ℝ) :
    lcphPhase φStar =
      if 0 ≤ Real.sin φStar then 2 * φStar - Real.pi / 2 else 3 * Real.pi / 2 := by rfl

/-- LCPH weight mapping for mapping center $(0, 0)$. -/
noncomputable def lcphWeight (φStar : ℝ) : ℂ :=
  lorentzianMap (lcphPhase φStar)

/-- Unfolding lemma for `lcphWeight`. -/
theorem lcphWeight_def (φStar : ℝ) : lcphWeight φStar = lorentzianMap (lcphPhase φStar) := by rfl

/-- Every LCPH weight lies on the Lorentzian resonance circle $\mathbb{Q}$. -/
theorem lcphWeight_mem_lorentzianCircle (φStar : ℝ) :
    lcphWeight φStar ∈ lorentzianCircle := lorentzianMap_mem_lorentzianCircle _

/-- On the closed upper half-plane ($\sin(\phi_n^\star) \ge 0$), `lcphWeight` equals
$\sin(\phi_n^\star) e^{j\phi_n^\star}$. -/
theorem lcphWeight_of_sin_nonneg {φStar : ℝ} (h : 0 ≤ Real.sin φStar) :
    lcphWeight φStar = (Real.sin φStar : ℂ) * unitIdealWeight φStar := by
  rw [lcphWeight_def, lcphPhase_def]; split_ifs
  rw [lorentzianMap_eq_sin_mul_exp, unitIdealWeight_def]

/-- On the closed upper half-plane ($\sin(\phi_n^\star) \ge 0$), `‖lcphWeight φStar‖ =
sin φStar`. -/
theorem norm_lcphWeight_of_sin_nonneg {φStar : ℝ} (h : 0 ≤ Real.sin φStar) :
    ‖lcphWeight φStar‖ = Real.sin φStar := by
  rw [lcphWeight_of_sin_nonneg h, norm_mul, norm_unitIdealWeight, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h]

/-- On the open lower half-plane ($\sin(\phi_n^\star) < 0$), `lcphWeight` is clipped to zero. -/
theorem lcphWeight_of_sin_neg {φStar : ℝ} (h : Real.sin φStar < 0) : lcphWeight φStar = 0 := by
  rw [lcphWeight_def, lcphPhase_def]; split_ifs with hge
  · exact absurd h (not_lt.mpr hge)
  · exact lorentzianMap_three_pi_div_two

/-- When $\cos(\phi_n^\star) \ne 0$, `lcphWeight` lies on `gmlchLine 0 0`. -/
theorem lcphWeight_on_gmlchLine (φStar : ℝ) (hcos : Real.cos φStar ≠ 0) :
    lcphWeight φStar = gmlchLine 0 0 φStar (lcphWeight φStar).re := by
  by_cases h : 0 ≤ Real.sin φStar
  · have hre : (lcphWeight φStar).re = 0 + Real.sin φStar * (Real.cos φStar - 0) := by
      rw [lcphWeight_of_sin_nonneg h]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, unitIdealWeight_re,
        unitIdealWeight_im, zero_mul, sub_zero, zero_add]
    rw [hre, gmlchLine_affine_combo 0 0 φStar (Real.sin φStar) hcos, lcphWeight_of_sin_nonneg h]
    simp
  · rw [lcphWeight_of_sin_neg (lt_of_not_ge h)]
    simpa using (gmlchLine_at_center 0 0 φStar).symm

/-- When $\cos(\phi_n^\star) \ne 0$, `lcphPhase` achieves zero GMLCH line residual at $(0, 0)$. -/
theorem gmlchLineResidual_lcph_eq_zero (φStar : ℝ) (hcos : Real.cos φStar ≠ 0) :
    gmlchLineResidual 0 0 φStar (lcphPhase φStar) = 0 := by
  rw [gmlchLineResidual_eq_zero_iff, ← lcphWeight_def]; exact lcphWeight_on_gmlchLine φStar hcos

/-- On the open lower half-plane ($\sin(\phi_n^\star) < 0$), `lcphPhase` achieves zero GMLCH line
residual unconditionally. -/
theorem gmlchLineResidual_lcph_of_sin_neg {φStar : ℝ} (h : Real.sin φStar < 0) :
    gmlchLineResidual 0 0 φStar (lcphPhase φStar) = 0 := by
  rw [gmlchLineResidual_eq_zero_iff, ← lcphWeight_def, lcphWeight_of_sin_neg h]
  simpa using (gmlchLine_at_center 0 0 φStar).symm

/-- Exact specialization of GMLCH at $(0, 0)$: `gmlchWeight 0 0 φStar = lcphWeight φStar` for
all $\phi_n^\star \in \mathbb{R}$, including $\cos(\phi_n^\star) = 0$. -/
theorem gmlchWeight_zero_zero (φStar : ℝ) : gmlchWeight 0 0 φStar = lcphWeight φStar := by
  have hc0 : ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = 0 := by simp
  have hc : ‖((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) - Complex.I / 2‖ ≤ 1 / 2 := by
    rw [hc0, zero_sub, norm_neg, norm_div, Complex.norm_I, Complex.norm_two]
  have hne : unitIdealWeight φStar ≠ ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
    rw [hc0]; intro h0; have hn := congrArg Norm.norm h0; simp at hn
  have hcomb := gmlchWeight_eq_affine_combo 0 0 φStar hc hne
  rw [hc0, mul_zero, zero_add] at hcomb
  have ht_eq : gmlchExitParam 0 0 φStar = (Real.sin φStar + |Real.sin φStar|) / 2 := by
    rw [gmlchExitParam_def, gmlchDiscriminant_def]; dsimp only
    rw [hc0, sub_zero, zero_sub, Complex.normSq_eq_norm_sq, norm_unitIdealWeight, one_pow]
    have hnsq2 : Complex.normSq (-(Complex.I / 2)) = 1 / 4 := by
      simp [Complex.normSq_apply]; norm_num
    have hb_eq : (-(Complex.I / 2)).re * (unitIdealWeight φStar).re +
        (-(Complex.I / 2)).im * (unitIdealWeight φStar).im = -Real.sin φStar / 2 := by
      simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.I_re, zero_div, neg_zero,
        zero_mul, Complex.neg_im, Complex.div_ofNat_im, Complex.I_im, unitIdealWeight_im,
        zero_add]
      ring
    rw [hb_eq, hnsq2, sub_self, mul_zero, sub_zero]
    have hsqrt : Real.sqrt ((-Real.sin φStar / 2) ^ 2) = |Real.sin φStar| / 2 := by
      rw [Real.sqrt_sq_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hsqrt, div_one]; ring
  rw [hcomb, ht_eq]
  by_cases hsin : 0 ≤ Real.sin φStar
  · rw [abs_of_nonneg hsin, lcphWeight_of_sin_nonneg hsin]
    rw [show (Real.sin φStar + Real.sin φStar) / 2 = Real.sin φStar by ring]
  · have hneg : Real.sin φStar < 0 := lt_of_not_ge hsin
    rw [abs_of_neg hneg, lcphWeight_of_sin_neg hneg]
    rw [show (Real.sin φStar + -Real.sin φStar) / 2 = 0 by ring, Complex.ofReal_zero, zero_mul]

/-- Specialization of `gmlchOperator` at $(0, 0)$ recovers the LCPH operator. -/
theorem gmlchOperator_zero_zero {ι : Type*} (φStar : ι → ℝ) :
    gmlchOperator 0 0 φStar = fun n ↦ lcphWeight (φStar n) := by
  funext n; rw [gmlchOperator_apply, gmlchWeight_zero_zero]

/-! ### Canonical Case 2: Lorentzian-Constrained Euclidean Hologram (LCEH) -/

/-- Oscillator phase $\phi_n = \arg(\hat{q}_n^\star - j/2)$ for LCEH. -/
noncomputable def lcehPhase (φStar : ℝ) : ℝ :=
  Complex.arg (unitIdealWeight φStar - Complex.I / 2)

/-- Unfolding lemma for `lcehPhase`. -/
theorem lcehPhase_def (φStar : ℝ) :
    lcehPhase φStar = Complex.arg (unitIdealWeight φStar - Complex.I / 2) := by rfl

/-- LCEH weight for mapping center $(0, 1/2)$. -/
noncomputable def lcehWeight (φStar : ℝ) : ℂ :=
  lcehProjection (unitIdealWeight φStar)

/-- Unfolding lemma for `lcehWeight`. -/
theorem lcehWeight_def (φStar : ℝ) :
    lcehWeight φStar = lcehProjection (unitIdealWeight φStar) := by rfl

/-- The LCEH weight coincides with `lorentzianMap (lcehPhase φStar)`. -/
theorem lcehWeight_eq_lorentzianMap (φStar : ℝ) :
    lcehWeight φStar = lorentzianMap (lcehPhase φStar) :=
  lcehProjection_eq_lorentzianMap_arg (unitIdealWeight_ne_lorentzianCenter φStar)

/-- Every LCEH weight lies on the Lorentzian resonance circle $\mathbb{Q}$. -/
theorem lcehWeight_mem_lorentzianCircle (φStar : ℝ) :
    lcehWeight φStar ∈ lorentzianCircle :=
  lcehProjection_mem_lorentzianCircle (unitIdealWeight_ne_lorentzianCenter φStar)

/-- For every $\hat{q}_n^\star$ and $q \in \mathbb{Q}$, `lcehWeight φStar` minimizes
$\|\hat{q}_n^\star - q\|$. -/
theorem norm_unitIdealWeight_sub_lcehWeight_le {φStar : ℝ} {q : ℂ}
    (hq : q ∈ lorentzianCircle) :
    ‖unitIdealWeight φStar - lcehWeight φStar‖ ≤ ‖unitIdealWeight φStar - q‖ :=
  norm_sub_lcehProjection_le (unitIdealWeight_ne_lorentzianCenter φStar) hq

/-- When $\cos(\phi_n^\star) \ne 0$, `lcehWeight` lies on `gmlchLine 0 (1 / 2)`. -/
theorem lcehWeight_on_gmlchLine (φStar : ℝ) (hcos : Real.cos φStar ≠ 0) :
    lcehWeight φStar = gmlchLine 0 (1 / 2) φStar (lcehWeight φStar).re := by
  let r : ℝ := ‖unitIdealWeight φStar - Complex.I / 2‖
  let t : ℝ := (1 / 2) / r
  have hcombo :
      lcehWeight φStar =
        ((1 - t : ℝ) : ℂ) * (((0 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) +
          (t : ℂ) * unitIdealWeight φStar := by
    rw [lcehWeight_def, lcehProjection_def]
    change Complex.I / 2 + (1 / 2 : ℂ) * ((unitIdealWeight φStar - Complex.I / 2) / (r : ℂ)) =
      ((1 - (1 / 2) / r : ℝ) : ℂ) * (((0 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) +
        (((1 / 2) / r : ℝ) : ℂ) * unitIdealWeight φStar
    push_cast; ring
  have hre : (lcehWeight φStar).re = 0 + t * (Real.cos φStar - 0) := by
    have h1 := congrArg Complex.re hcombo; simpa [unitIdealWeight_re] using h1
  rw [hre, gmlchLine_affine_combo 0 (1 / 2) φStar t hcos, ← hcombo]

/-- When $\cos(\phi_n^\star) \ne 0$, `lcehPhase` achieves zero GMLCH line residual at
$(0, 1/2)$. -/
theorem gmlchLineResidual_lceh_eq_zero (φStar : ℝ) (hcos : Real.cos φStar ≠ 0) :
    gmlchLineResidual 0 (1 / 2) φStar (lcehPhase φStar) = 0 := by
  rw [gmlchLineResidual_eq_zero_iff, ← lcehWeight_eq_lorentzianMap]
  exact lcehWeight_on_gmlchLine φStar hcos

/-- Exact specialization of GMLCH at $(0, 1/2)$: `gmlchWeight 0 (1 / 2) φStar = lcehWeight φStar`
for all $\phi_n^\star \in \mathbb{R}$, including $\cos(\phi_n^\star) = 0$. -/
theorem gmlchWeight_zero_half (φStar : ℝ) : gmlchWeight 0 (1 / 2) φStar = lcehWeight φStar := by
  have hc_eq : ((0 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ) = Complex.I / 2 := by
    push_cast; ring
  have hc : ‖((0 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ) - Complex.I / 2‖ ≤ 1 / 2 := by
    rw [hc_eq, sub_self, norm_zero]; norm_num
  have hne : unitIdealWeight φStar ≠ ((0 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ) := by
    rw [hc_eq]; exact unitIdealWeight_ne_lorentzianCenter φStar
  have hr_pos : 0 < ‖unitIdealWeight φStar - Complex.I / 2‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (unitIdealWeight_ne_lorentzianCenter φStar))
  have ht_eq : gmlchExitParam 0 (1 / 2) φStar =
      1 / (2 * ‖unitIdealWeight φStar - Complex.I / 2‖) := by
    rw [gmlchExitParam_def, gmlchDiscriminant_def]; dsimp only
    rw [hc_eq, sub_self, Complex.normSq_zero, zero_sub]
    simp only [Complex.zero_re, zero_mul, Complex.zero_im, add_zero, neg_zero]
    rw [Complex.normSq_eq_norm_sq]
    set r : ℝ := ‖unitIdealWeight φStar - Complex.I / 2‖
    have hnum : (0 : ℝ) ^ 2 - r ^ 2 * -(1 / 4 : ℝ) = (r / 2) ^ 2 := by ring
    rw [hnum, Real.sqrt_sq (by positivity), zero_add]
    have hr0 : r ≠ 0 := hr_pos.ne'
    field_simp [hr0]
  rw [gmlchWeight_eq_affine_combo 0 (1 / 2) φStar hc hne, hc_eq, ht_eq, lcehWeight_def,
    lcehProjection_def]
  push_cast; ring

/-- Specialization of `gmlchOperator` at $(0, 1/2)$ recovers the LCEH operator. -/
theorem gmlchOperator_zero_half {ι : Type*} (φStar : ι → ℝ) :
    gmlchOperator 0 (1 / 2) φStar = fun n ↦ lcehWeight (φStar n) := by
  funext n; rw [gmlchOperator_apply, gmlchWeight_zero_half]

/-! ### Canonical Case 3: Lorentzian-Constrained Unitary Shift Hologram (LCUSH) -/

/-- LCUSH weight $(j + \hat{q}_n^\star) / 2$ for mapping center $(0, 1)$. -/
noncomputable def lcushWeight (φStar : ℝ) : ℂ :=
  (Complex.I + unitIdealWeight φStar) / 2

/-- Unfolding lemma for `lcushWeight`. -/
theorem lcushWeight_def (φStar : ℝ) :
    lcushWeight φStar = (Complex.I + unitIdealWeight φStar) / 2 := by rfl

/-- The LCUSH weight coincides with `lorentzianMap φStar`. -/
theorem lcushWeight_eq_lorentzianMap (φStar : ℝ) :
    lcushWeight φStar = lorentzianMap φStar := by
  rw [lcushWeight_def, unitIdealWeight_def, lorentzianMap_def]

/-- Every LCUSH weight lies on the Lorentzian resonance circle $\mathbb{Q}$. -/
theorem lcushWeight_mem_lorentzianCircle (φStar : ℝ) :
    lcushWeight φStar ∈ lorentzianCircle := by
  rw [lcushWeight_eq_lorentzianMap]; exact lorentzianMap_mem_lorentzianCircle φStar

/-- The LCUSH weight is the midpoint of $j$ and $\hat{q}_n^\star$. -/
theorem lcushWeight_eq_midpoint (φStar : ℝ) :
    lcushWeight φStar = (1 / 2 : ℂ) * Complex.I + (1 / 2 : ℂ) * unitIdealWeight φStar := by
  rw [lcushWeight_def]; ring

/-- When $\cos(\phi_n^\star) \ne 0$, `lcushWeight` lies on `gmlchLine 0 1`. -/
theorem lcushWeight_on_gmlchLine (φStar : ℝ) (hcos : Real.cos φStar ≠ 0) :
    lcushWeight φStar = gmlchLine 0 1 φStar (lcushWeight φStar).re := by
  have hre : (lcushWeight φStar).re = 0 + (1 / 2 : ℝ) * (Real.cos φStar - 0) := by
    rw [lcushWeight_eq_lorentzianMap, lorentzianMap_re]; ring
  rw [hre, gmlchLine_affine_combo 0 1 φStar (1 / 2) hcos, lcushWeight_def]
  push_cast; ring

/-- When $\cos(\phi_n^\star) \ne 0$, setting $\phi_n = \phi_n^\star$ achieves zero GMLCH line
residual at $(0, 1)$. -/
theorem gmlchLineResidual_lcush_eq_zero (φStar : ℝ) (hcos : Real.cos φStar ≠ 0) :
    gmlchLineResidual 0 1 φStar φStar = 0 := by
  rw [gmlchLineResidual_eq_zero_iff, ← lcushWeight_eq_lorentzianMap]
  exact lcushWeight_on_gmlchLine φStar hcos

/-- Exact specialization of GMLCH at $(0, 1)$: `gmlchWeight 0 1 φStar = lcushWeight φStar` for
all $\phi_n^\star \in \mathbb{R}$, including $\hat{q}_n^\star = j$ and $\cos(\phi_n^\star) = 0$. -/
theorem gmlchWeight_zero_one (φStar : ℝ) : gmlchWeight 0 1 φStar = lcushWeight φStar := by
  have hc_eq : ((0 : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ) = Complex.I := by simp
  have hnorm_w : ‖((0 : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ) - Complex.I / 2‖ = 1 / 2 := by
    rw [hc_eq, show Complex.I - Complex.I / 2 = Complex.I / 2 by ring, norm_div, Complex.norm_I,
      Complex.norm_two]
  by_cases hqI : unitIdealWeight φStar = Complex.I
  · rw [gmlchWeight_def, lcushWeight_def]; dsimp only
    have hu0 : unitIdealWeight φStar - (((0 : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) = 0 := by
      rw [hc_eq, hqI, sub_self]
    split_ifs with h1 h2
    · exact False.elim (h1.1 hu0)
    · rw [hc_eq, hqI]; ring
    · exact False.elim (h2 hnorm_w.le)
  · have hne : unitIdealWeight φStar ≠ ((0 : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ) := by
      rw [hc_eq]; exact hqI
    have ha : Complex.normSq (unitIdealWeight φStar - Complex.I) = 2 * (1 - Real.sin φStar) := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, unitIdealWeight_re, unitIdealWeight_im,
        Complex.I_re, Complex.I_im, sub_zero]
      linarith [Real.cos_sq_add_sin_sq φStar]
    have ha_pos : 0 < 2 * (1 - Real.sin φStar) := by
      rw [← ha]; exact Complex.normSq_pos.mpr (sub_ne_zero.mpr hqI)
    have hsin_ne : 1 - Real.sin φStar ≠ 0 := by linarith
    have ht_eq : gmlchExitParam 0 1 φStar = 1 / 2 := by
      rw [gmlchExitParam_def, gmlchDiscriminant_def]; dsimp only
      rw [hc_eq, show Complex.I - Complex.I / 2 = Complex.I / 2 by ring]
      have hb : (Complex.I / 2).re * (unitIdealWeight φStar - Complex.I).re +
          (Complex.I / 2).im * (unitIdealWeight φStar - Complex.I).im =
          (Real.sin φStar - 1) / 2 := by
        simp [Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
      have hnsq2 : Complex.normSq (Complex.I / 2) - 1 / 4 = 0 := by
        simp [Complex.normSq_apply]; norm_num
      rw [ha, hb, hnsq2, mul_zero, sub_zero]
      have hsqrt : Real.sqrt (((Real.sin φStar - 1) / 2) ^ 2) = (1 - Real.sin φStar) / 2 := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith)]; ring
      rw [hsqrt]; field_simp [hsin_ne]; ring
    rw [gmlchWeight_eq_affine_combo 0 1 φStar hnorm_w.le hne, hc_eq, ht_eq, lcushWeight_def]
    push_cast; ring

/-- Specialization of `gmlchOperator` at $(0, 1)$ recovers the LCUSH operator. -/
theorem gmlchOperator_zero_one {ι : Type*} (φStar : ι → ℝ) :
    gmlchOperator 0 1 φStar = fun n ↦ lcushWeight (φStar n) := by
  funext n; rw [gmlchOperator_apply, gmlchWeight_zero_one]

/-! ### Non-Vacuity Witness for `gmlchOperator` -/

private theorem lcehWeight_re_eq (φ : ℝ) :
    (lcehWeight φ).re = Real.cos φ / (2 * ‖unitIdealWeight φ - Complex.I / 2‖) := by
  rw [lcehWeight_def, lcehProjection_def]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.I_re, Complex.mul_re,
    Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.I_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im, unitIdealWeight_re, unitIdealWeight_im]
  ring

private theorem lcehWeight_im_sub_half (φ : ℝ) :
    (lcehWeight φ).im - 1 / 2 =
      (Real.sin φ - 1 / 2) / (2 * ‖unitIdealWeight φ - Complex.I / 2‖) := by
  rw [lcehWeight_def, lcehProjection_def]
  simp only [Complex.add_im, Complex.div_ofNat_im, Complex.I_im, Complex.mul_im,
    Complex.div_ofNat_re, Complex.one_re, Complex.one_im, Complex.I_re, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im, unitIdealWeight_re, unitIdealWeight_im]
  ring

/-- Joint intended-domain non-vacuity witness for `gmlchOperator` on a $2 \times 2$ DMA array at
the LCEH center $(0, 1/2)$: constructs an injective family $\phi^\star : \mathrm{Fin}\,2 \times
\mathrm{Fin}\,2 \to \mathbb{R}$ satisfying `IsLorentzianDmaWeights`, zero `gmlchLineResidual` at
every element, and pairwise distinct output weights. -/
theorem exists_gmlchOperator_witness_fin_two :
    ∃ (φStar : Fin 2 × Fin 2 → ℝ),
      Function.Injective φStar ∧
      IsLorentzianDmaWeights (fun i l ↦ gmlchOperator 0 (1 / 2) φStar (i, l)) ∧
      (∀ p, gmlchLineResidual 0 (1 / 2) (φStar p) (gmlchPhase 0 (1 / 2) (φStar p)) = 0) ∧
      Function.Injective (gmlchOperator 0 (1 / 2) φStar) := by
  let φStar : Fin 2 × Fin 2 → ℝ := fun p ↦
    match p with
    | (0, 0) => Real.pi / 4
    | (0, 1) => 3 * Real.pi / 4
    | (1, 0) => Real.pi
    | (1, 1) => 0
  have hr (φ : ℝ) : 0 < 2 * ‖unitIdealWeight φ - Complex.I / 2‖ :=
    mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (unitIdealWeight_ne_lorentzianCenter φ)))
  have hre_pos {φ : ℝ} (h : 0 < Real.cos φ) : 0 < (lcehWeight φ).re := by
    rw [lcehWeight_re_eq]; exact div_pos h (hr _)
  have hre_neg {φ : ℝ} (h : Real.cos φ < 0) : (lcehWeight φ).re < 0 := by
    rw [lcehWeight_re_eq]; exact div_neg_of_neg_of_pos h (hr _)
  have him_gt {φ : ℝ} (h : 1 / 2 < Real.sin φ) : 1 / 2 < (lcehWeight φ).im := by
    have : 0 < (lcehWeight φ).im - 1 / 2 := by
      rw [lcehWeight_im_sub_half]; exact div_pos (by linarith) (hr _)
    linarith
  have him_lt {φ : ℝ} (h : Real.sin φ < 1 / 2) : (lcehWeight φ).im < 1 / 2 := by
    have : (lcehWeight φ).im - 1 / 2 < 0 := by
      rw [lcehWeight_im_sub_half]; exact div_neg_of_neg_of_pos (by linarith) (hr _)
    linarith
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by positivity)).mpr (by norm_num)
  have h3pi : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
  have hcos00 : 0 < Real.cos (φStar (0, 0)) := by
    dsimp [φStar]; rw [Real.cos_pi_div_four]; positivity
  have hcos01 : Real.cos (φStar (0, 1)) < 0 := by
    dsimp [φStar]; rw [h3pi, Real.cos_pi_sub, Real.cos_pi_div_four]; linarith
  have hcos10 : Real.cos (φStar (1, 0)) < 0 := by dsimp [φStar]; rw [Real.cos_pi]; norm_num
  have hcos11 : 0 < Real.cos (φStar (1, 1)) := by dsimp [φStar]; rw [Real.cos_zero]; norm_num
  have hre00 := hre_pos hcos00; have hre01 := hre_neg hcos01
  have hre10 := hre_neg hcos10; have hre11 := hre_pos hcos11
  have him00 : 1 / 2 < (lcehWeight (φStar (0, 0))).im :=
    him_gt (by dsimp [φStar]; rw [Real.sin_pi_div_four]; linarith)
  have him01 : 1 / 2 < (lcehWeight (φStar (0, 1))).im :=
    him_gt (by dsimp [φStar]; rw [h3pi, Real.sin_pi_sub, Real.sin_pi_div_four]; linarith)
  have him10 : (lcehWeight (φStar (1, 0))).im < 1 / 2 :=
    him_lt (by dsimp [φStar]; rw [Real.sin_pi]; norm_num)
  have him11 : (lcehWeight (φStar (1, 1))).im < 1 / 2 :=
    him_lt (by dsimp [φStar]; rw [Real.sin_zero]; norm_num)
  have hinj_op : Function.Injective (gmlchOperator 0 (1 / 2) φStar) := by
    intro ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ heq; rw [gmlchOperator_zero_half] at heq
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    fin_cases i₁ <;> fin_cases l₁ <;> fin_cases i₂ <;> fin_cases l₂ <;>
      first | rfl | (exfalso; linarith)
  have hinj_phi : Function.Injective φStar := fun p₁ p₂ hφ ↦
    hinj_op (by rw [gmlchOperator_apply, gmlchOperator_apply, hφ])
  have hc : ‖(((0 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) - Complex.I / 2‖ ≤ 1 / 2 := by
    rw [show (((0 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ)) - Complex.I / 2 = 0 by push_cast; ring,
      norm_zero]; norm_num
  have hcos_ne : ∀ p : Fin 2 × Fin 2, Real.cos (φStar p) ≠ 0 := by
    intro ⟨i, l⟩; fin_cases i <;> fin_cases l
    exacts [hcos00.ne', hcos01.ne, hcos10.ne, hcos11.ne']
  refine ⟨φStar, hinj_phi, isLorentzianDmaWeights_gmlchOperator 0 (1 / 2) φStar, ?_, hinj_op⟩
  exact fun p ↦ gmlchLineResidual_gmlchPhase_eq_zero 0 (1 / 2) (φStar p) hc (hcos_ne p)

end Papers.arxiv_2505_08356

end
