module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Rendon Restrepo, O. Gressel, "An
   efficient spectral Poisson solver for the nirvana-III code: the shearing-box case with
   vertical vacuum boundary conditions", arXiv:2510.10070 (v2),
   https://arxiv.org/abs/2510.10070v2, DOI: https://doi.org/10.1051/0004-6361/202557659. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_10070.Defs
import Papers.arxiv_2510_10070.GreensFunction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 3D Mixed-Boundary Gaussian Analytic Test (`arXiv:2510.10070v2`)

Formalization of Section 3.2 (Equations (20)–(22) & lines 418–419) of S. Rendon Restrepo and
O. Gressel, *"An efficient spectral Poisson solver for the nirvana-III code: the shearing-box case
with vertical vacuum boundary conditions"* (`arXiv:2510.10070v2`, `A&A` 706, A65, 2026).

## Main declarations

* `hasDerivAt_gaussianModePlus`, `hasDerivAt_gaussianModeMinus`,
  `deriv_gaussianVerticalProfile3D`, `deriv2_gaussianVerticalProfile3D`,
  `laplacian3D_gaussianPotential3D`, `gaussianVerticalProfile3D_vacuum_bc_top`,
  `gaussianVerticalProfile3D_vacuum_bc_bot`, `gaussianPotential3D_eq_greenConvolution1D`:
  particular mode ODEs, 3D Poisson equation `∇²Φ = 4 π G ρ`, Robin/Dirichlet-to-Neumann vacuum
  matching conditions at `z = ±L_z/2`, and equivalence with the screened Helmholtz convolution.
* `gaussianGlobalVerticalProfile3D`, `gaussianGlobalPotential3D`,
  `gaussianGlobalPotential3D_eq_of_mem`, `laplacian3D_gaussianGlobalPotential3D_eq_poisson`,
  `laplacian3D_gaussianGlobalPotential3D_of_lt_abs`, `differentiable_z_gaussianGlobalPotential3D`,
  `continuous_deriv_z_gaussianGlobalPotential3D`, `tendsto_gaussianGlobalPotential3D_atTop`,
  `tendsto_gaussianGlobalPotential3D_atBot`: global vacuum extension with `C¹` boundary matching
  and vertical decay at infinity.
-/

public section

namespace Papers.arxiv_2510_10070

open MeasureTheory Set Real Filter

/-! ### Private Calculus and Normalization Helpers -/

private lemma continuous_erf : Continuous TauCeti.Real.erf :=
  continuous_iff_continuousAt.mpr fun x ↦ (TauCeti.Real.hasDerivAt_erf x).continuousAt

private lemma gaussian_normalization_factor :
    √(π / 2) * (2 / √π) * (1 / √2) = 1 := by
  have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.sqrt_div Real.pi_nonneg 2]
  calc (√π / √2) * (2 / √π) * (1 / √2) = (√π / √π) * (2 / (√2 * √2)) := by ring
    _ = 1 := by rw [div_self hpi, hsq2]; norm_num

private lemma hasDerivAt_erf_linear (a b z : ℝ) :
    HasDerivAt (fun w ↦ TauCeti.Real.erf ((a * w + b) / √2))
      (2 / √π * (a / √2) * Real.exp (-(((a * z + b) / √2) ^ 2))) z := by
  have hlin : HasDerivAt (fun w ↦ (a * w + b) / √2) (a / √2) z := by
    simpa [id_eq] using (((hasDerivAt_id z).const_mul a).add_const b).div_const √2
  exact ((TauCeti.Real.hasDerivAt_erf ((a * z + b) / √2)).comp z hlin).congr_deriv (by ring)

private lemma hasDerivAt_cos_mul (a x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (a * t)) (-a * Real.sin (a * x)) x := by
  have h : HasDerivAt (fun t ↦ a * t) a x := by
    simpa [id_eq] using (hasDerivAt_id x).const_mul a
  exact ((Real.hasDerivAt_cos (a * x)).comp x h).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (a x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (a * t)) (a * Real.cos (a * x)) x := by
  have h : HasDerivAt (fun t ↦ a * t) a x := by
    simpa [id_eq] using (hasDerivAt_id x).const_mul a
  exact ((Real.hasDerivAt_sin (a * x)).comp x h).congr_deriv (by ring)

private lemma deriv2_cos_mul (a x : ℝ) :
    deriv2 (fun t ↦ Real.cos (a * t)) x = -(a ^ 2) * Real.cos (a * x) := by
  rw [deriv2_apply, show deriv (fun t ↦ Real.cos (a * t)) = fun t ↦ -a * Real.sin (a * t)
    from funext fun t ↦ (hasDerivAt_cos_mul a t).deriv]
  exact (((hasDerivAt_sin_mul a x).const_mul (-a)).congr_deriv (by ring)).deriv

private lemma deriv2_exp_linear (c a b z : ℝ) :
    deriv2 (fun w ↦ c * Real.exp (a * w + b)) z = a ^ 2 * (c * Real.exp (a * z + b)) := by
  have hlin : ∀ w : ℝ, HasDerivAt (fun s ↦ a * s + b) a w := fun w ↦ by
    simpa [id_eq] using ((hasDerivAt_id w).const_mul a).add_const b
  have hd1 : ∀ w : ℝ, HasDerivAt (fun s ↦ c * Real.exp (a * s + b))
      (c * a * Real.exp (a * w + b)) w := fun w ↦
    (((hlin w).exp).const_mul c).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s ↦ c * a * Real.exp (a * s + b))
      (a ^ 2 * (c * Real.exp (a * z + b))) z :=
    (((hlin z).exp).const_mul (c * a)).congr_deriv (by ring)
  rw [deriv2_apply, show deriv (fun w ↦ c * Real.exp (a * w + b)) =
    fun w ↦ c * a * Real.exp (a * w + b) from funext fun w ↦ (hd1 w).deriv]
  exact hd2.deriv

private lemma deriv2_const_mul_fn (α : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun u ↦ deriv (fun u' ↦ α * g u') u) t = α * deriv2 g t := by
  rw [show (fun u ↦ deriv (fun u' ↦ α * g u') u) = fun u ↦ α * deriv g u
    from funext fun u ↦ deriv_const_mul_field α, deriv_const_mul_field α, deriv2_apply]

private lemma hasDerivAt_piecewise_Icc {a b : ℝ} (hab : a < b)
    (f f_bot f_in f_top : ℝ → ℝ)
    (h_bot : ∀ w ≤ a, f w = f_bot w) (h_in : ∀ w ∈ Icc a b, f w = f_in w)
    (h_top : ∀ w ≥ b, f w = f_top w) :
    (∀ z ∈ Ioo a b, ∀ d : ℝ, HasDerivAt f_in d z → HasDerivAt f d z) ∧
    (∀ z : ℝ, b < z → ∀ d : ℝ, HasDerivAt f_top d z → HasDerivAt f d z) ∧
    (∀ z : ℝ, z < a → ∀ d : ℝ, HasDerivAt f_bot d z → HasDerivAt f d z) ∧
    (∀ d : ℝ, HasDerivAt f_in d b → HasDerivAt f_top d b → HasDerivAt f d b) ∧
    (∀ d : ℝ, HasDerivAt f_bot d a → HasDerivAt f_in d a → HasDerivAt f d a) := by
  refine ⟨fun z hz d hd ↦ hd.congr_of_eventuallyEq ?_,
    fun z hz d hd ↦ hd.congr_of_eventuallyEq ?_,
    fun z hz d hd ↦ hd.congr_of_eventuallyEq ?_, fun d h1 h2 ↦ ?_, fun d h1 h2 ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw; exact h_in w (Ioo_subset_Icc_self hw)
  · filter_upwards [Ioi_mem_nhds hz] with w hw; exact h_top w hw.le
  · filter_upwards [Iio_mem_nhds hz] with w hw; exact h_bot w hw.le
  · have hu := ((h1.hasDerivWithinAt (s := Iic b)).congr_of_eventuallyEq
      (by filter_upwards [inter_mem_nhdsWithin (Iic b) (Ioi_mem_nhds hab)] with w hw
          exact h_in w ⟨hw.2.le, hw.1⟩) (h_in b (right_mem_Icc.mpr hab.le))).union
      ((h2.hasDerivWithinAt (s := Ici b)).congr_of_eventuallyEq
        (by filter_upwards [self_mem_nhdsWithin] with w hw; exact h_top w hw)
        (h_top b le_rfl))
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · have hu := ((h1.hasDerivWithinAt (s := Iic a)).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with w hw; exact h_bot w hw)
      (h_bot a le_rfl)).union
      ((h2.hasDerivWithinAt (s := Ici a)).congr_of_eventuallyEq
        (by filter_upwards [inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds hab)] with w hw
            exact h_in w ⟨hw.1, hw.2.le⟩) (h_in a (left_mem_Icc.mpr hab.le)))
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

private lemma continuous_piecewise_Icc (a b : ℝ) {g g_bot g_in g_top : ℝ → ℝ}
    (hg_bot : Continuous g_bot) (hg_in : Continuous g_in) (hg_top : Continuous g_top)
    (h_bot : ∀ w ≤ a, g w = g_bot w) (h_in : ∀ w ∈ Icc a b, g w = g_in w)
    (h_top : ∀ w ≥ b, g w = g_top w) : Continuous g := by
  have h123 := ((hg_bot.continuousOn.congr fun w hw ↦ h_bot w hw).union_of_isClosed
    (hg_in.continuousOn.congr fun w hw ↦ h_in w hw) isClosed_Iic isClosed_Icc).union_of_isClosed
    (hg_top.continuousOn.congr fun w hw ↦ h_top w hw)
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have huniv : (Iic a ∪ Icc a b) ∪ Ici b = univ := by
    ext w
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total w a with ha | ha <;> rcases le_total w b with hb | hb <;>
      simp [ha, hb]
  rwa [huniv, continuousOn_univ] at h123


/-! ### Section 3.2 (Eqs. (20)–(22) & lines 418–419): 3D Mixed-BC Gaussian Test -/

private lemma norm_waveVector_pos {kx ky : ℝ} (hkxy : (kx, ky) ≠ (0, 0)) :
    0 < √(kx ^ 2 + ky ^ 2) := by
  refine Real.sqrt_pos.mpr ?_
  by_cases hkx : kx = 0
  · have : 0 < ky ^ 2 := sq_pos_of_ne_zero (fun h ↦ hkxy (Prod.ext hkx h))
    linarith [sq_nonneg kx]
  · have : 0 < kx ^ 2 := sq_pos_of_ne_zero hkx
    linarith [sq_nonneg ky]

private lemma gaussianMode_exponent_identity {k H : ℝ} (hH : H ≠ 0) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (z : ℝ) :
    (k * H / 2) * (k * H + s * (2 * z / H)) - ((k * H + s * (z / H)) / √2) ^ 2 =
      -(1 / 2 : ℝ) * (z / H) ^ 2 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hsq2]
  calc (k * H / 2) * (k * H + s * (2 * z / H)) - (k * H + s * (z / H)) ^ 2 / 2
      = -(1 / 2 : ℝ) * (z / H) ^ 2 + (1 - s ^ 2) * ((z / H) ^ 2 / 2) := by
        field_simp [hH]; ring
    _ = -(1 / 2 : ℝ) * (z / H) ^ 2 := by rw [hs2]; ring

private lemma hasDerivAt_gaussianMode_aux {k H : ℝ} (hk : k ≠ 0) (hH : H ≠ 0)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℝ) :
    HasDerivAt
      (fun w ↦ √(π / 2) * (H / (2 * k)) *
        Real.exp ((k * H / 2) * (k * H + s * (2 * w / H))) *
        TauCeti.Real.erf ((k * H + s * (w / H)) / √2))
      (s * k * (√(π / 2) * (H / (2 * k)) *
        Real.exp ((k * H / 2) * (k * H + s * (2 * z / H))) *
        TauCeti.Real.erf ((k * H + s * (z / H)) / √2)) +
        s * (1 / (2 * k)) * Real.exp (-(1 / 2 : ℝ) * (z / H) ^ 2)) z := by
  have hexp_arg : HasDerivAt (fun w ↦ (k * H / 2) * (k * H + s * (2 * w / H))) (s * k) z := by
    have h1 : HasDerivAt (fun w ↦ s * (2 * w / H)) (s * (2 / H)) z := by
      simpa [id_eq] using (((hasDerivAt_id z).const_mul 2).div_const H).const_mul s
    refine ((h1.const_add (k * H)).const_mul (k * H / 2)).congr_deriv ?_
    field_simp [hH]
  have herf0 : HasDerivAt (fun w ↦ TauCeti.Real.erf ((k * H + s * (w / H)) / √2))
      (2 / √π * (s / H / √2) * Real.exp (-(((s / H * z + k * H) / √2) ^ 2))) z := by
    have h0 := hasDerivAt_erf_linear (s / H) (k * H) z
    rw [show (fun w ↦ TauCeti.Real.erf ((s / H * w + k * H) / √2)) =
      fun w ↦ TauCeti.Real.erf ((k * H + s * (w / H)) / √2) from funext fun w ↦ by ring_nf] at h0
    exact h0.congr_deriv (by ring)
  refine (((hexp_arg.exp).const_mul (√(π / 2) * (H / (2 * k)))).mul herf0).congr_deriv ?_
  have hexp_comb : Real.exp ((k * H / 2) * (k * H + s * (2 * z / H))) *
      Real.exp (-(((s / H * z + k * H) / √2) ^ 2)) = Real.exp (-(1 / 2 : ℝ) * (z / H) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    rw [show -(((s / H * z + k * H) / √2) ^ 2) = -(((k * H + s * (z / H)) / √2) ^ 2) by ring,
      ← sub_eq_add_neg, gaussianMode_exponent_identity hH hs z]
  calc √(π / 2) * (H / (2 * k)) *
          (Real.exp ((k * H / 2) * (k * H + s * (2 * z / H))) * (s * k)) *
          TauCeti.Real.erf ((k * H + s * (z / H)) / √2) +
        √(π / 2) * (H / (2 * k)) * Real.exp ((k * H / 2) * (k * H + s * (2 * z / H))) *
          (2 / √π * (s / H / √2) * Real.exp (-(((s / H * z + k * H) / √2) ^ 2)))
      = s * k * (√(π / 2) * (H / (2 * k)) * Real.exp ((k * H / 2) * (k * H + s * (2 * z / H))) *
          TauCeti.Real.erf ((k * H + s * (z / H)) / √2)) +
        s * (√(π / 2) * (2 / √π) * (1 / √2)) * (1 / (2 * k)) *
          (Real.exp ((k * H / 2) * (k * H + s * (2 * z / H))) *
            Real.exp (-(((s / H * z + k * H) / √2) ^ 2))) := by
        field_simp [hk, hH]
    _ = _ := by rw [gaussian_normalization_factor, hexp_comb]; ring

/-- First-order ODE `F_+'(z) = k F_+(z) + (1 / (2k)) exp(-(1/2)(z/H)²)` satisfied by the
particular vertical mode `F_+(z)` (`aa57659-25.tex`, Sect. 3.2, Eq. (22)). -/
theorem hasDerivAt_gaussianModePlus {k H : ℝ} (hk : k ≠ 0) (hH : H ≠ 0) (z : ℝ) :
    HasDerivAt (gaussianModePlus k H)
      (k * gaussianModePlus k H z + (1 / (2 * k)) * Real.exp (-(1 / 2 : ℝ) * (z / H) ^ 2)) z := by
  rw [show gaussianModePlus k H = fun w ↦ √(π / 2) * (H / (2 * k)) *
    Real.exp ((k * H / 2) * (k * H + 1 * (2 * w / H))) *
    TauCeti.Real.erf ((k * H + 1 * (w / H)) / √2) from
      funext fun w ↦ by rw [gaussianModePlus_def]; ring_nf]
  simpa [gaussianModePlus_def] using hasDerivAt_gaussianMode_aux hk hH (Or.inl rfl) z

/-- First-order ODE `F_-'(z) = -k F_-(z) - (1 / (2k)) exp(-(1/2)(z/H)²)` satisfied by the
particular vertical mode `F_-(z)` (`aa57659-25.tex`, Sect. 3.2, Eq. (22)). -/
theorem hasDerivAt_gaussianModeMinus {k H : ℝ} (hk : k ≠ 0) (hH : H ≠ 0) (z : ℝ) :
    HasDerivAt (gaussianModeMinus k H)
      (-k * gaussianModeMinus k H z -
        (1 / (2 * k)) * Real.exp (-(1 / 2 : ℝ) * (z / H) ^ 2)) z := by
  rw [show gaussianModeMinus k H = fun w ↦ √(π / 2) * (H / (2 * k)) *
    Real.exp ((k * H / 2) * (k * H + (-1) * (2 * w / H))) *
    TauCeti.Real.erf ((k * H + (-1) * (w / H)) / √2) from
      funext fun w ↦ by rw [gaussianModeMinus_def]; ring_nf]
  simpa [gaussianModeMinus_def, sub_eq_add_neg] using
    hasDerivAt_gaussianMode_aux hk hH (Or.inr rfl) z

/-- First derivative of the 3D vertical profile `2 a cosh(k z) + F_+(z) + F_-(z)`
(`aa57659-25.tex`, Sect. 3.2, Eq. (21)). -/
theorem deriv_gaussianVerticalProfile3D {Lz k H : ℝ} (hk : k ≠ 0) (hH : H ≠ 0) (z : ℝ) :
    deriv (gaussianVerticalProfile3D Lz k H) z =
      2 * gaussianCoeff3D Lz k H * k * Real.sinh (k * z) +
        k * (gaussianModePlus k H z - gaussianModeMinus k H z) := by
  have hlin : HasDerivAt (fun w ↦ k * w) k z := by
    simpa [id_eq] using (hasDerivAt_id z).const_mul k
  have hcosh := ((Real.hasDerivAt_cosh (k * z)).comp z hlin).const_mul
    (2 * gaussianCoeff3D Lz k H)
  rw [funext (gaussianVerticalProfile3D_def Lz k H)]
  exact (((hcosh.add (hasDerivAt_gaussianModePlus hk hH z)).add
    (hasDerivAt_gaussianModeMinus hk hH z)).deriv).trans (by ring)

/-- Second-order screened Helmholtz ODE `(d²/dz² - k²) V(z) = exp(-(1/2)(z/H)²)` satisfied by
the 3D vertical profile (`aa57659-25.tex`, Sect. 3.2, Eqs. (20)–(21)). -/
theorem deriv2_gaussianVerticalProfile3D {Lz k H : ℝ} (hk : k ≠ 0) (hH : H ≠ 0) (z : ℝ) :
    deriv2 (gaussianVerticalProfile3D Lz k H) z -
      k ^ 2 * gaussianVerticalProfile3D Lz k H z =
        Real.exp (-(1 / 2 : ℝ) * (z / H) ^ 2) := by
  rw [deriv2_apply, funext (deriv_gaussianVerticalProfile3D hk hH)]
  have hlin : HasDerivAt (fun w ↦ k * w) k z := by
    simpa [id_eq] using (hasDerivAt_id z).const_mul k
  have hsinh := ((Real.hasDerivAt_sinh (k * z)).comp z hlin).const_mul
    (2 * gaussianCoeff3D Lz k H * k)
  have hmodes := ((hasDerivAt_gaussianModePlus hk hH z).sub
    (hasDerivAt_gaussianModeMinus hk hH z)).const_mul k
  have hsum : HasDerivAt
      (fun x ↦ 2 * gaussianCoeff3D Lz k H * k * Real.sinh (k * x) +
        k * (gaussianModePlus k H x - gaussianModeMinus k H x)) _ z := hsinh.add hmodes
  rw [hsum.deriv, gaussianVerticalProfile3D_def]
  field_simp [hk]; ring

private lemma laplacian3D_cos_mul (G kx ky : ℝ) (V : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    laplacian3D (fun q : ℝ × ℝ × ℝ ↦
      4 * π * G * Real.cos (kx * q.1) * Real.cos (ky * q.2.1) * V q.2.2) p =
      4 * π * G * Real.cos (kx * p.1) * Real.cos (ky * p.2.1) *
        (deriv2 V p.2.2 - (kx ^ 2 + ky ^ 2) * V p.2.2) := by
  have hx : (fun x' ↦ 4 * π * G * Real.cos (kx * x') * Real.cos (ky * p.2.1) * V p.2.2) =
      fun x' ↦ (4 * π * G * Real.cos (ky * p.2.1) * V p.2.2) * Real.cos (kx * x') :=
    funext fun x' ↦ by ring
  have hy : (fun y' ↦ 4 * π * G * Real.cos (kx * p.1) * Real.cos (ky * y') * V p.2.2) =
      fun y' ↦ (4 * π * G * Real.cos (kx * p.1) * V p.2.2) * Real.cos (ky * y') :=
    funext fun y' ↦ by ring
  have hz : (fun z' ↦ 4 * π * G * Real.cos (kx * p.1) * Real.cos (ky * p.2.1) * V z') =
      fun z' ↦ (4 * π * G * Real.cos (kx * p.1) * Real.cos (ky * p.2.1)) * V z' := rfl
  rw [laplacian3D_def, hx, hy, hz,
    deriv2_const_mul_fn (4 * π * G * Real.cos (ky * p.2.1) * V p.2.2),
    deriv2_const_mul_fn (4 * π * G * Real.cos (kx * p.1) * V p.2.2),
    deriv2_const_mul_fn (4 * π * G * Real.cos (kx * p.1) * Real.cos (ky * p.2.1)),
    deriv2_cos_mul kx p.1, deriv2_cos_mul ky p.2.1]
  ring

/-- Three-dimensional Poisson equation `∇²Φ(x, y, z) = 4 π G ρ(x, y, z)` for the mixed-BC
Gaussian test inside `z ∈ [-L_z/2, L_z/2]` (`aa57659-25.tex`, Sect. 3.2, Eqs. (20)–(21)). -/
theorem laplacian3D_gaussianPotential3D {G Lz kx ky H : ℝ} {p : ℝ × ℝ × ℝ}
    (hkxy : (kx, ky) ≠ (0, 0)) (hH : H ≠ 0) (hz : p.2.2 ∈ Icc (-Lz / 2) (Lz / 2)) :
    laplacian3D (gaussianPotential3D G Lz kx ky H) p =
      4 * π * G * gaussianDensity3D Lz kx ky H p := by
  set k : ℝ := √(kx ^ 2 + ky ^ 2)
  have hk_ne : k ≠ 0 := (norm_waveVector_pos hkxy).ne'
  have hk_sq : k ^ 2 = kx ^ 2 + ky ^ 2 := Real.sq_sqrt (by positivity)
  rw [show gaussianPotential3D G Lz kx ky H = fun q ↦
    4 * π * G * Real.cos (kx * q.1) * Real.cos (ky * q.2.1) *
      gaussianVerticalProfile3D Lz k H q.2.2 from
        funext (gaussianPotential3D_def G Lz kx ky H),
    laplacian3D_cos_mul, ← hk_sq,
    deriv2_gaussianVerticalProfile3D (Lz := Lz) hk_ne hH p.2.2,
    gaussianDensity3D_def, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
  ring

/-- Top Robin / Dirichlet-to-Neumann vacuum matching condition
`V'(L_z/2) + k V(L_z/2) = 0` (`aa57659-25.tex`, Sect. 3.2, Eqs. (21)–(22)). -/
theorem gaussianVerticalProfile3D_vacuum_bc_top {Lz k H : ℝ} (hk : k ≠ 0) (hH : H ≠ 0) :
    deriv (gaussianVerticalProfile3D Lz k H) (Lz / 2) +
      k * gaussianVerticalProfile3D Lz k H (Lz / 2) = 0 := by
  rw [deriv_gaussianVerticalProfile3D hk hH, gaussianVerticalProfile3D_def,
    gaussianCoeff3D_def, gaussianModePlus_def]
  have hexp : Real.exp ((k * H) ^ 2 / 2) * (Real.sinh (k * (Lz / 2)) + Real.cosh (k * (Lz / 2))) =
      Real.exp ((k * H / 2) * (k * H + 2 * (Lz / 2) / H)) := by
    rw [Real.sinh_add_cosh, ← Real.exp_add]; congr 1; field_simp [hH]
  rw [show (k * H + Lz / (2 * H)) / √2 = (k * H + (Lz / 2) / H) / √2 by ring]
  calc _ = -2 * k * √(π / 2) * (H / (2 * k)) *
          (Real.exp ((k * H) ^ 2 / 2) * (Real.sinh (k * (Lz / 2)) + Real.cosh (k * (Lz / 2)))) *
          TauCeti.Real.erf ((k * H + (Lz / 2) / H) / √2) +
          2 * k * √(π / 2) * (H / (2 * k)) *
            Real.exp ((k * H / 2) * (k * H + 2 * (Lz / 2) / H)) *
            TauCeti.Real.erf ((k * H + (Lz / 2) / H) / √2) := by ring
    _ = 0 := by rw [hexp]; ring

/-- Bottom Robin / Dirichlet-to-Neumann vacuum matching condition
`V'(-L_z/2) - k V(-L_z/2) = 0` (`aa57659-25.tex`, Sect. 3.2, Eqs. (21)–(22)). -/
theorem gaussianVerticalProfile3D_vacuum_bc_bot {Lz k H : ℝ} (hk : k ≠ 0) (hH : H ≠ 0) :
    deriv (gaussianVerticalProfile3D Lz k H) (-Lz / 2) -
      k * gaussianVerticalProfile3D Lz k H (-Lz / 2) = 0 := by
  rw [deriv_gaussianVerticalProfile3D hk hH, gaussianVerticalProfile3D_def,
    gaussianCoeff3D_def, gaussianModeMinus_def]
  have hsc : Real.sinh (k * (-Lz / 2)) - Real.cosh (k * (-Lz / 2)) = -Real.exp (k * (Lz / 2)) := by
    rw [show k * (-Lz / 2) = -(k * (Lz / 2)) by ring, Real.sinh_neg, Real.cosh_neg]
    linarith [Real.sinh_add_cosh (k * (Lz / 2))]
  have hexp : Real.exp ((k * H) ^ 2 / 2 + k * (Lz / 2)) =
      Real.exp ((k * H / 2) * (k * H - 2 * (-Lz / 2) / H)) := by
    congr 1; field_simp [hH]; ring
  rw [show (k * H + Lz / (2 * H)) / √2 = (k * H - (-Lz / 2) / H) / √2 by ring]
  calc _ = -2 * k * √(π / 2) * (H / (2 * k)) *
          (Real.exp ((k * H) ^ 2 / 2) * (Real.sinh (k * (-Lz / 2)) - Real.cosh (k * (-Lz / 2)))) *
          TauCeti.Real.erf ((k * H - (-Lz / 2) / H) / √2) -
          2 * k * √(π / 2) * (H / (2 * k)) *
            Real.exp ((k * H / 2) * (k * H - 2 * (-Lz / 2) / H)) *
            TauCeti.Real.erf ((k * H - (-Lz / 2) / H) / √2) := by ring
    _ = 0 := by rw [hsc, mul_neg, ← Real.exp_add, hexp]; ring

private lemma hasDerivAt_helmholtz_gaussian_aux {k H : ℝ} (hk : k ≠ 0) (hH : H ≠ 0)
    (s z z' : ℝ) (hs : s = 1 ∨ s = -1) :
    HasDerivAt
      (fun w ↦ -√(π / 2) * (H / (2 * k)) * Real.exp (-s * k * z + (k * H) ^ 2 / 2) *
        TauCeti.Real.erf ((w / H - s * k * H) / √2))
      (-(1 / (2 * k)) * Real.exp (-s * k * z) * Real.exp (s * k * z') *
        Real.exp (-(1 / 2 : ℝ) * (z' / H) ^ 2)) z' := by
  have herf0 := hasDerivAt_erf_linear (1 / H) (-s * k * H) z'
  rw [show (fun w ↦ TauCeti.Real.erf ((1 / H * w + -s * k * H) / √2)) =
    fun w ↦ TauCeti.Real.erf ((w / H - s * k * H) / √2) from funext fun w ↦ by ring_nf] at herf0
  refine (herf0.const_mul
    (-√(π / 2) * (H / (2 * k)) * Real.exp (-s * k * z + (k * H) ^ 2 / 2))).congr_deriv ?_
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hexp_comb : Real.exp (-s * k * z + (k * H) ^ 2 / 2) *
      Real.exp (-(((1 / H * z' + -s * k * H) / √2) ^ 2)) =
      Real.exp (-s * k * z) * Real.exp (s * k * z') * Real.exp (-(1 / 2 : ℝ) * (z' / H) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, div_pow, hsq2]
    congr 1
    calc -s * k * z + (k * H) ^ 2 / 2 + -((1 / H * z' + -s * k * H) ^ 2 / 2)
        = -s * k * z + s * k * z' - (1 / 2 : ℝ) * (z' / H) ^ 2 +
            (1 - s ^ 2) * ((k * H) ^ 2 / 2) := by field_simp [hH]; ring
      _ = _ := by rw [hs2]; ring
  calc -√(π / 2) * (H / (2 * k)) * Real.exp (-s * k * z + (k * H) ^ 2 / 2) *
          (2 / √π * (1 / H / √2) * Real.exp (-(((1 / H * z' + -s * k * H) / √2) ^ 2)))
      = -(√(π / 2) * (2 / √π) * (1 / √2)) * (1 / (2 * k)) *
          (Real.exp (-s * k * z + (k * H) ^ 2 / 2) *
            Real.exp (-(((1 / H * z' + -s * k * H) / √2) ^ 2))) := by field_simp [hk, hH]
    _ = _ := by rw [gaussian_normalization_factor, hexp_comb]; ring

private lemma gaussianVerticalProfile3D_eq_helmholtz_integral {Lz k H z : ℝ}
    (hk : k ≠ 0) (hH : H ≠ 0) (hz : z ∈ Icc (-Lz / 2) (Lz / 2)) :
    gaussianVerticalProfile3D Lz k H z =
      ∫ z' in (-Lz / 2)..(Lz / 2),
        helmholtzGreen1D k (z - z') * Real.exp (-(1 / 2 : ℝ) * (z' / H) ^ 2) := by
  have hcont_all : Continuous (fun z' ↦
      helmholtzGreen1D k (z - z') * Real.exp (-(1 / 2 : ℝ) * (z' / H) ^ 2)) := by
    simp only [helmholtzGreen1D_of_ne_zero hk]; fun_prop
  let Ql : ℝ → ℝ := fun w ↦ -√(π / 2) * (H / (2 * k)) * Real.exp (-k * z + (k * H) ^ 2 / 2) *
    TauCeti.Real.erf ((w / H - k * H) / √2)
  let Qr : ℝ → ℝ := fun w ↦ -√(π / 2) * (H / (2 * k)) * Real.exp (k * z + (k * H) ^ 2 / 2) *
    TauCeti.Real.erf ((w / H + k * H) / √2)
  have hftc_l := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z' _ ↦ hasDerivAt_helmholtz_gaussian_aux hk hH 1 z z' (Or.inl rfl))
    ((by fun_prop : Continuous fun z' ↦ -(1 / (2 * k)) * Real.exp (-1 * k * z) *
      Real.exp (1 * k * z') * Real.exp (-(1 / 2 : ℝ) * (z' / H) ^ 2)).intervalIntegrable
      (-Lz / 2) z)
  have hftc_r := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z' _ ↦ hasDerivAt_helmholtz_gaussian_aux hk hH (-1) z z' (Or.inr rfl))
    ((by fun_prop : Continuous fun z' ↦ -(1 / (2 * k)) * Real.exp (-(-1) * k * z) *
      Real.exp ((-1) * k * z') * Real.exp (-(1 / 2 : ℝ) * (z' / H) ^ 2)).intervalIntegrable
      z (Lz / 2))
  have hint_l : ∫ z' in (-Lz / 2)..z,
      helmholtzGreen1D k (z - z') * Real.exp (-(1 / 2 : ℝ) * (z' / H) ^ 2) =
        Ql z - Ql (-Lz / 2) := by
    have hq : ∀ w, Ql w = -√(π / 2) * (H / (2 * k)) * Real.exp (-1 * k * z + (k * H) ^ 2 / 2) *
        TauCeti.Real.erf ((w / H - 1 * k * H) / √2) := fun w ↦ by dsimp [Ql]; ring_nf
    rw [hq z, hq (-Lz / 2), ← hftc_l]
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hz.1] at hz'
    rw [helmholtzGreen1D_of_ne_zero hk, abs_of_nonneg (sub_nonneg.mpr hz'.2),
      show -k * (z - z') = -1 * k * z + 1 * k * z' by ring, Real.exp_add]
    ring
  have hint_r : ∫ z' in z..(Lz / 2),
      helmholtzGreen1D k (z - z') * Real.exp (-(1 / 2 : ℝ) * (z' / H) ^ 2) =
        Qr (Lz / 2) - Qr z := by
    have hq : ∀ w, Qr w = -√(π / 2) * (H / (2 * k)) * Real.exp (-(-1) * k * z + (k * H) ^ 2 / 2) *
        TauCeti.Real.erf ((w / H - (-1) * k * H) / √2) := fun w ↦ by dsimp [Qr]; ring_nf
    rw [hq (Lz / 2), hq z, ← hftc_r]
    refine intervalIntegral.integral_congr fun z' hz' ↦ ?_
    rw [uIcc_of_le hz.2] at hz'
    rw [helmholtzGreen1D_of_ne_zero hk, abs_of_nonpos (sub_nonpos.mpr hz'.1), neg_sub,
      show -k * (z' - z) = -(-1) * k * z + (-1) * k * z' by ring, Real.exp_add]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_all.intervalIntegrable (μ := volume) (-Lz / 2) z)
    (hcont_all.intervalIntegrable (μ := volume) z (Lz / 2)),
    hint_l, hint_r]
  dsimp only [Ql, Qr]
  rw [show (z / H - k * H) / √2 = -((k * H - z / H) / √2) by ring, TauCeti.Real.erf_neg,
    show (-Lz / 2 / H - k * H) / √2 = -((k * H + Lz / (2 * H)) / √2) by ring, TauCeti.Real.erf_neg,
    show (z / H + k * H) / √2 = (k * H + z / H) / √2 by ring,
    show (Lz / 2 / H + k * H) / √2 = (k * H + Lz / (2 * H)) / √2 by ring,
    gaussianVerticalProfile3D_def, gaussianCoeff3D_def, gaussianModePlus_def, gaussianModeMinus_def,
    ← show Real.exp (-k * z + (k * H) ^ 2 / 2) = Real.exp ((k * H / 2) * (k * H - 2 * z / H))
      from congrArg Real.exp (by field_simp [hH]; ring),
    ← show Real.exp (k * z + (k * H) ^ 2 / 2) = Real.exp ((k * H / 2) * (k * H + 2 * z / H))
      from congrArg Real.exp (by field_simp [hH]; ring),
    Real.cosh_eq, show -(k * z) = -k * z by ring]
  simp only [Real.exp_add]; ring

/-- Exact equivalence between the 3D mixed-BC Gaussian potential and the 1D screened Helmholtz
Green's function convolution (`aa57659-25.tex`, Sect. 3.2, Eqs. (20)–(22)). -/
theorem gaussianPotential3D_eq_greenConvolution1D {G Lz kx ky H : ℝ} {p : ℝ × ℝ × ℝ}
    (hH : H ≠ 0) (hkxy : (kx, ky) ≠ (0, 0))
    (hz : p.2.2 ∈ Icc (-Lz / 2) (Lz / 2)) :
    gaussianPotential3D G Lz kx ky H p =
      Real.cos (kx * p.1) * Real.cos (ky * p.2.1) *
        greenConvolution1D G Lz (√(kx ^ 2 + ky ^ 2))
          (fun z' ↦ Real.exp (-(1 / 2 : ℝ) * (z' / H) ^ 2)) p.2.2 := by
  have hk_ne : √(kx ^ 2 + ky ^ 2) ≠ 0 := (norm_waveVector_pos hkxy).ne'
  rw [gaussianPotential3D_def, greenConvolution1D_def,
    gaussianVerticalProfile3D_eq_helmholtz_integral hk_ne hH hz]
  ring

/-- Global vertical profile `V_global(z)` extending `gaussianVerticalProfile3D` to all of
`ℝ`, matching the exponentially decaying vacuum solutions `V(±L_z/2) exp(-k (|z| - L_z/2))`
outside `[-L_z/2, L_z/2]` (`aa57659-25.tex`, Sect. 3.2, lines 418–419 & Eqs. (21)–(22)). -/
noncomputable def gaussianGlobalVerticalProfile3D (Lz k H z : ℝ) : ℝ :=
  if z ∈ Icc (-Lz / 2) (Lz / 2) then
    gaussianVerticalProfile3D Lz k H z
  else if Lz / 2 < z then
    gaussianVerticalProfile3D Lz k H (Lz / 2) * Real.exp (-k * (z - Lz / 2))
  else
    gaussianVerticalProfile3D Lz k H (-Lz / 2) * Real.exp (k * (z + Lz / 2))

/-- Unfolding lemma for `gaussianGlobalVerticalProfile3D`. -/
theorem gaussianGlobalVerticalProfile3D_def (Lz k H z : ℝ) :
    gaussianGlobalVerticalProfile3D Lz k H z =
      if z ∈ Icc (-Lz / 2) (Lz / 2) then
        gaussianVerticalProfile3D Lz k H z
      else if Lz / 2 < z then
        gaussianVerticalProfile3D Lz k H (Lz / 2) * Real.exp (-k * (z - Lz / 2))
      else
        gaussianVerticalProfile3D Lz k H (-Lz / 2) * Real.exp (k * (z + Lz / 2)) := by
  unfold gaussianGlobalVerticalProfile3D; rfl

/-- Global 3D gravitational potential extending `gaussianPotential3D` to all of
`ℝ × ℝ × ℝ`, solving the 3D Poisson equation inside `z ∈ (-L_z/2, L_z/2)` and the 3D vacuum
Laplace equation with exponential decay as `|z| → ∞` in `|z| > L_z/2`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419 & Eqs. (21)–(22)). -/
noncomputable def gaussianGlobalPotential3D (G Lz kx ky H : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  4 * π * G * Real.cos (kx * p.1) * Real.cos (ky * p.2.1) *
    gaussianGlobalVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H p.2.2

/-- Unfolding lemma for `gaussianGlobalPotential3D`. -/
theorem gaussianGlobalPotential3D_def (G Lz kx ky H : ℝ) (p : ℝ × ℝ × ℝ) :
    gaussianGlobalPotential3D G Lz kx ky H p =
      4 * π * G * Real.cos (kx * p.1) * Real.cos (ky * p.2.1) *
        gaussianGlobalVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H p.2.2 := by
  unfold gaussianGlobalPotential3D; rfl

/-- Even vertical reflection symmetry `V(-z) = V(z)` of the 3D vertical profile
(`aa57659-25.tex`, Sect. 3.2, Eqs. (21)–(22)). -/
theorem gaussianVerticalProfile3D_neg (Lz k H z : ℝ) :
    gaussianVerticalProfile3D Lz k H (-z) = gaussianVerticalProfile3D Lz k H z := by
  rw [gaussianVerticalProfile3D_def, gaussianVerticalProfile3D_def,
    gaussianModePlus_def, gaussianModePlus_def, gaussianModeMinus_def, gaussianModeMinus_def,
    show k * -z = -(k * z) by ring, Real.cosh_neg,
    show (k * H / 2) * (k * H + 2 * (-z) / H) = (k * H / 2) * (k * H - 2 * z / H) by ring,
    show (k * H + (-z) / H) / √2 = (k * H - z / H) / √2 by ring,
    show (k * H / 2) * (k * H - 2 * (-z) / H) = (k * H / 2) * (k * H + 2 * z / H) by ring,
    show (k * H - (-z) / H) / √2 = (k * H + z / H) / √2 by ring]
  ring

/-- Inside `[-L_z/2, L_z/2]`, `gaussianGlobalVerticalProfile3D` coincides with
`gaussianVerticalProfile3D` (`aa57659-25.tex`, Sect. 3.2, Eq. (21)). -/
theorem gaussianGlobalVerticalProfile3D_eq_of_mem {Lz k H z : ℝ}
    (hz : z ∈ Icc (-Lz / 2) (Lz / 2)) :
    gaussianGlobalVerticalProfile3D Lz k H z = gaussianVerticalProfile3D Lz k H z := by
  rw [gaussianGlobalVerticalProfile3D_def, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]

/-- Above the slab (`z ≥ L_z/2`), `gaussianGlobalVerticalProfile3D` decays exponentially as
`V(L_z/2) exp(-k (z - L_z/2))` (`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem gaussianGlobalVerticalProfile3D_eq_of_ge {Lz k H z : ℝ}
    (hLz : 0 < Lz) (hz : Lz / 2 ≤ z) :
    gaussianGlobalVerticalProfile3D Lz k H z =
      gaussianVerticalProfile3D Lz k H (Lz / 2) * Real.exp (-k * (z - Lz / 2)) := by
  rw [gaussianGlobalVerticalProfile3D_def]
  rcases eq_or_lt_of_le hz with rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨by linarith, le_rfl⟩).elim,
      show -k * (Lz / 2 - Lz / 2) = 0 by ring, Real.exp_zero, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hgt),
      ite_eq_left_iff.mpr fun h ↦ (h hgt).elim]

/-- Below the slab (`z ≤ -L_z/2`), `gaussianGlobalVerticalProfile3D` decays exponentially as
`V(-L_z/2) exp(k (z + L_z/2))` (`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem gaussianGlobalVerticalProfile3D_eq_of_le {Lz k H z : ℝ}
    (hLz : 0 < Lz) (hz : z ≤ -Lz / 2) :
    gaussianGlobalVerticalProfile3D Lz k H z =
      gaussianVerticalProfile3D Lz k H (-Lz / 2) * Real.exp (k * (z + Lz / 2)) := by
  rw [gaussianGlobalVerticalProfile3D_def]
  rcases eq_or_lt_of_le hz with rfl | hlt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨le_rfl, by linarith⟩).elim,
      show k * (-Lz / 2 + Lz / 2) = 0 by ring, Real.exp_zero, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hlt),
      ite_eq_right_iff.mpr fun h ↦ by linarith]

/-- Everywhere outside `[-L_z/2, L_z/2]` (`|z| > L_z/2`), `gaussianGlobalVerticalProfile3D`
equals `V(L_z/2) exp(-k (|z| - L_z/2))` (`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem gaussianGlobalVerticalProfile3D_eq_of_lt_abs {Lz k H z : ℝ}
    (hLz : 0 < Lz) (hz : Lz / 2 < |z|) :
    gaussianGlobalVerticalProfile3D Lz k H z =
      gaussianVerticalProfile3D Lz k H (Lz / 2) * Real.exp (-k * (|z| - Lz / 2)) := by
  rcases lt_abs.mp hz with hgt | hlt
  · rw [gaussianGlobalVerticalProfile3D_eq_of_ge hLz hgt.le, abs_of_pos (by linarith)]
  · rw [gaussianGlobalVerticalProfile3D_eq_of_le hLz (by linarith), abs_of_neg (by linarith),
      show -Lz / 2 = -(Lz / 2) by ring, gaussianVerticalProfile3D_neg]
    congr 1; ring

/-- Inside `z ∈ [-L_z/2, L_z/2]`, `gaussianGlobalPotential3D` coincides identically with
`gaussianPotential3D` (`aa57659-25.tex`, Sect. 3.2, Eq. (21)). -/
theorem gaussianGlobalPotential3D_eq_of_mem {G Lz kx ky H : ℝ} {p : ℝ × ℝ × ℝ}
    (hz : p.2.2 ∈ Icc (-Lz / 2) (Lz / 2)) :
    gaussianGlobalPotential3D G Lz kx ky H p = gaussianPotential3D G Lz kx ky H p := by
  rw [gaussianGlobalPotential3D_def, gaussianPotential3D_def,
    gaussianGlobalVerticalProfile3D_eq_of_mem hz]

private lemma hasDerivAt_gaussianGlobalVerticalProfile3D {Lz k H : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) (hH : H ≠ 0) (z : ℝ) :
    HasDerivAt (gaussianGlobalVerticalProfile3D Lz k H)
      (if z ∈ Icc (-Lz / 2) (Lz / 2) then
        deriv (gaussianVerticalProfile3D Lz k H) z
      else if Lz / 2 < z then
        -k * gaussianVerticalProfile3D Lz k H (Lz / 2) * Real.exp (-k * (z - Lz / 2))
      else
        k * gaussianVerticalProfile3D Lz k H (-Lz / 2) * Real.exp (k * (z + Lz / 2))) z := by
  have hab : -Lz / 2 < Lz / 2 := by linarith
  have hdiff_in : Differentiable ℝ (gaussianVerticalProfile3D Lz k H) := fun w ↦ by
    have hlin : HasDerivAt (fun s ↦ k * s) k w := by
      simpa [id_eq] using (hasDerivAt_id w).const_mul k
    have hcosh := ((Real.hasDerivAt_cosh (k * w)).comp w hlin).const_mul
      (2 * gaussianCoeff3D Lz k H)
    rw [funext (gaussianVerticalProfile3D_def Lz k H)]
    exact ((hcosh.add (hasDerivAt_gaussianModePlus hk hH w)).add
      (hasDerivAt_gaussianModeMinus hk hH w)).differentiableAt
  have hd_top : ∀ w : ℝ, HasDerivAt
      (fun u ↦ gaussianVerticalProfile3D Lz k H (Lz / 2) * Real.exp (-k * (u - Lz / 2)))
      (-k * gaussianVerticalProfile3D Lz k H (Lz / 2) * Real.exp (-k * (w - Lz / 2))) w :=
        fun w ↦ by
    have hlin : HasDerivAt (fun s ↦ -k * (s - Lz / 2)) (-k) w := by
      simpa [id_eq] using ((hasDerivAt_id w).sub_const (Lz / 2)).const_mul (-k)
    exact (((Real.hasDerivAt_exp _).comp w hlin).const_mul
      (gaussianVerticalProfile3D Lz k H (Lz / 2))).congr_deriv (by ring)
  have hd_bot : ∀ w : ℝ, HasDerivAt
      (fun u ↦ gaussianVerticalProfile3D Lz k H (-Lz / 2) * Real.exp (k * (u + Lz / 2)))
      (k * gaussianVerticalProfile3D Lz k H (-Lz / 2) * Real.exp (k * (w + Lz / 2))) w := fun w ↦ by
    have hlin : HasDerivAt (fun s ↦ k * (s + Lz / 2)) k w := by
      simpa [id_eq] using ((hasDerivAt_id w).add_const (Lz / 2)).const_mul k
    exact (((Real.hasDerivAt_exp _).comp w hlin).const_mul
      (gaussianVerticalProfile3D Lz k H (-Lz / 2))).congr_deriv (by ring)
  have hp := hasDerivAt_piecewise_Icc hab (gaussianGlobalVerticalProfile3D Lz k H) _
    (gaussianVerticalProfile3D Lz k H) _
    (fun w hw ↦ gaussianGlobalVerticalProfile3D_eq_of_le hLz hw)
    (fun w hw ↦ gaussianGlobalVerticalProfile3D_eq_of_mem hw)
    (fun w hw ↦ gaussianGlobalVerticalProfile3D_eq_of_ge hLz hw)
  by_cases hz_mem : z ∈ Icc (-Lz / 2) (Lz / 2)
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hz_mem).elim]
    rcases eq_or_lt_of_le hz_mem.1 with hbot_eq | hbot_lt
    · rw [← hbot_eq]
      have hbc : deriv (gaussianVerticalProfile3D Lz k H) (-Lz / 2) =
          k * gaussianVerticalProfile3D Lz k H (-Lz / 2) * Real.exp (k * (-Lz / 2 + Lz / 2)) := by
        rw [show k * (-Lz / 2 + Lz / 2) = 0 by ring, Real.exp_zero, mul_one]
        linarith [gaussianVerticalProfile3D_vacuum_bc_bot (Lz := Lz) hk hH]
      exact hp.2.2.2.2 _ (by rw [hbc]; exact hd_bot (-Lz / 2)) (hdiff_in (-Lz / 2)).hasDerivAt
    · rcases eq_or_lt_of_le hz_mem.2 with htop_eq | htop_lt
      · rw [htop_eq]
        have hbc : deriv (gaussianVerticalProfile3D Lz k H) (Lz / 2) =
            -k * gaussianVerticalProfile3D Lz k H (Lz / 2) * Real.exp (-k * (Lz / 2 - Lz / 2)) := by
          rw [show -k * (Lz / 2 - Lz / 2) = 0 by ring, Real.exp_zero, mul_one]
          linarith [gaussianVerticalProfile3D_vacuum_bc_top (Lz := Lz) hk hH]
        exact hp.2.2.2.1 _ (hdiff_in (Lz / 2)).hasDerivAt (by rw [hbc]; exact hd_top (Lz / 2))
      · exact hp.1 z ⟨hbot_lt, htop_lt⟩ _ (hdiff_in z).hasDerivAt
  · rw [ite_eq_right_iff.mpr fun h ↦ (hz_mem h).elim]
    by_cases hgt : Lz / 2 < z
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hgt).elim]; exact hp.2.1 z hgt _ (hd_top z)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hgt h).elim]
      exact hp.2.2.1 z (by by_contra hge; exact hz_mem ⟨not_lt.mp hge, not_lt.mp hgt⟩) _ (hd_bot z)

/-- `C¹` boundary derivative matching at `z = L_z/2`: `gaussianGlobalVerticalProfile3D` is
differentiable across `z = L_z/2` with derivative equal to `V'(L_z/2) = -k V(L_z/2)`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem hasDerivAt_gaussianGlobalVerticalProfile3D_top {Lz k H : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) (hH : H ≠ 0) :
    HasDerivAt (gaussianGlobalVerticalProfile3D Lz k H)
      (deriv (gaussianVerticalProfile3D Lz k H) (Lz / 2)) (Lz / 2) := by
  have hd := hasDerivAt_gaussianGlobalVerticalProfile3D hLz hk hH (Lz / 2)
  rwa [ite_eq_left_iff.mpr fun h ↦ (h ⟨by linarith, le_rfl⟩).elim] at hd

/-- `C¹` boundary derivative matching at `z = -L_z/2`: `gaussianGlobalVerticalProfile3D` is
differentiable across `z = -L_z/2` with derivative equal to `V'(-L_z/2) = k V(-L_z/2)`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem hasDerivAt_gaussianGlobalVerticalProfile3D_bot {Lz k H : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) (hH : H ≠ 0) :
    HasDerivAt (gaussianGlobalVerticalProfile3D Lz k H)
      (deriv (gaussianVerticalProfile3D Lz k H) (-Lz / 2)) (-Lz / 2) := by
  have hd := hasDerivAt_gaussianGlobalVerticalProfile3D hLz hk hH (-Lz / 2)
  rwa [ite_eq_left_iff.mpr fun h ↦ (h ⟨le_rfl, by linarith⟩).elim] at hd

/-- Global differentiability of `gaussianGlobalVerticalProfile3D` on all of `ℝ`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem differentiable_gaussianGlobalVerticalProfile3D {Lz k H : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) (hH : H ≠ 0) :
    Differentiable ℝ (gaussianGlobalVerticalProfile3D Lz k H) :=
  fun z ↦ (hasDerivAt_gaussianGlobalVerticalProfile3D hLz hk hH z).differentiableAt

/-- Global continuity of `gaussianGlobalVerticalProfile3D` on all of `ℝ`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem continuous_gaussianGlobalVerticalProfile3D {Lz k H : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) (hH : H ≠ 0) :
    Continuous (gaussianGlobalVerticalProfile3D Lz k H) :=
  (differentiable_gaussianGlobalVerticalProfile3D hLz hk hH).continuous

/-- Global `C¹` regularity: the derivative `V_global'` of `gaussianGlobalVerticalProfile3D` is
continuous on all of `ℝ` (`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem continuous_deriv_gaussianGlobalVerticalProfile3D {Lz k H : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) (hH : H ≠ 0) :
    Continuous (deriv (gaussianGlobalVerticalProfile3D Lz k H)) := by
  have hab : -Lz / 2 ≤ Lz / 2 := by linarith
  have hcont_in : Continuous (deriv (gaussianVerticalProfile3D Lz k H)) := by
    rw [funext (deriv_gaussianVerticalProfile3D hk hH)]
    have hp : Continuous (gaussianModePlus k H) :=
      continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_gaussianModePlus hk hH w).continuousAt
    have hm : Continuous (gaussianModeMinus k H) :=
      continuous_iff_continuousAt.mpr fun w ↦ (hasDerivAt_gaussianModeMinus hk hH w).continuousAt
    exact (continuous_const.mul (Real.continuous_sinh.comp (by fun_prop))).add
      (continuous_const.mul (hp.sub hm))
  refine continuous_piecewise_Icc (-Lz / 2) (Lz / 2)
    (by fun_prop : Continuous fun w : ℝ ↦
      k * gaussianVerticalProfile3D Lz k H (-Lz / 2) * Real.exp (k * (w + Lz / 2)))
    hcont_in
    (by fun_prop : Continuous fun w : ℝ ↦
      -k * gaussianVerticalProfile3D Lz k H (Lz / 2) * Real.exp (-k * (w - Lz / 2)))
    (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · rw [(hasDerivAt_gaussianGlobalVerticalProfile3D hLz hk hH w).deriv]
    rcases eq_or_lt_of_le hw with rfl | hlt
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨le_rfl, hab⟩).elim,
        show k * (-Lz / 2 + Lz / 2) = 0 by ring, Real.exp_zero, mul_one]
      linarith [gaussianVerticalProfile3D_vacuum_bc_bot (Lz := Lz) hk hH]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hlt),
        ite_eq_right_iff.mpr fun h ↦ by linarith]
  · rw [(hasDerivAt_gaussianGlobalVerticalProfile3D hLz hk hH w).deriv,
      ite_eq_left_iff.mpr fun h ↦ (h hw).elim]
  · rw [(hasDerivAt_gaussianGlobalVerticalProfile3D hLz hk hH w).deriv]
    rcases eq_or_lt_of_le hw with rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hab, le_rfl⟩).elim,
        show -k * (Lz / 2 - Lz / 2) = 0 by ring, Real.exp_zero, mul_one]
      linarith [gaussianVerticalProfile3D_vacuum_bc_top (Lz := Lz) hk hH]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hgt),
        ite_eq_left_iff.mpr fun h ↦ (h hgt).elim]

/-- Global continuity of `gaussianGlobalPotential3D` on `ℝ × ℝ × ℝ`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem continuous_gaussianGlobalPotential3D {G Lz kx ky H : ℝ}
    (hLz : 0 < Lz) (hkxy : (kx, ky) ≠ (0, 0)) (hH : H ≠ 0) :
    Continuous (gaussianGlobalPotential3D G Lz kx ky H) := by
  rw [funext (gaussianGlobalPotential3D_def G Lz kx ky H)]
  have hv := continuous_gaussianGlobalVerticalProfile3D hLz (norm_waveVector_pos hkxy).ne' hH
  exact ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).mul
    (Real.continuous_cos.comp (continuous_const.mul (continuous_fst.comp continuous_snd)))).mul
    (hv.comp (continuous_snd.comp continuous_snd))

/-- Global vertical differentiability of `gaussianGlobalPotential3D` in `z` across `ℝ`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem differentiable_z_gaussianGlobalPotential3D {G Lz kx ky H : ℝ}
    (hLz : 0 < Lz) (hkxy : (kx, ky) ≠ (0, 0)) (hH : H ≠ 0) (x y : ℝ) :
    Differentiable ℝ (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z)) := by
  rw [show (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z)) =
    fun z ↦ (4 * π * G * Real.cos (kx * x) * Real.cos (ky * y)) *
      gaussianGlobalVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H z from
        funext fun z ↦ gaussianGlobalPotential3D_def G Lz kx ky H (x, y, z)]
  exact (differentiable_gaussianGlobalVerticalProfile3D hLz
    (norm_waveVector_pos hkxy).ne' hH).const_mul _

/-- Global vertical `C¹` continuity of `∂Φ_global/∂z` in `z` across `ℝ`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem continuous_deriv_z_gaussianGlobalPotential3D {G Lz kx ky H : ℝ}
    (hLz : 0 < Lz) (hkxy : (kx, ky) ≠ (0, 0)) (hH : H ≠ 0) (x y : ℝ) :
    Continuous (deriv (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z))) := by
  have hz : (fun w ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, w)) =
      fun w ↦ (4 * π * G * Real.cos (kx * x) * Real.cos (ky * y)) *
        gaussianGlobalVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H w :=
    funext fun w ↦ gaussianGlobalPotential3D_def G Lz kx ky H (x, y, w)
  rw [show deriv (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z)) =
    fun z ↦ (4 * π * G * Real.cos (kx * x) * Real.cos (ky * y)) *
      deriv (gaussianGlobalVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H) z from
        funext fun z ↦ by rw [hz, deriv_const_mul_field]]
  exact continuous_const.mul (continuous_deriv_gaussianGlobalVerticalProfile3D hLz
    (norm_waveVector_pos hkxy).ne' hH)

/-- `C¹` vertical boundary derivative matching for `gaussianGlobalPotential3D` at `z = L_z/2`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem hasDerivAt_z_gaussianGlobalPotential3D_top {G Lz kx ky H : ℝ}
    (hLz : 0 < Lz) (hkxy : (kx, ky) ≠ (0, 0)) (hH : H ≠ 0) (x y : ℝ) :
    HasDerivAt (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z))
      (deriv (fun z ↦ gaussianPotential3D G Lz kx ky H (x, y, z)) (Lz / 2)) (Lz / 2) := by
  rw [show (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z)) =
    fun z ↦ (4 * π * G * Real.cos (kx * x) * Real.cos (ky * y)) *
      gaussianGlobalVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H z from
        funext fun z ↦ gaussianGlobalPotential3D_def G Lz kx ky H (x, y, z),
    show (fun z ↦ gaussianPotential3D G Lz kx ky H (x, y, z)) =
    fun z ↦ (4 * π * G * Real.cos (kx * x) * Real.cos (ky * y)) *
      gaussianVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H z from
        funext fun z ↦ gaussianPotential3D_def G Lz kx ky H (x, y, z),
    deriv_const_mul_field]
  exact (hasDerivAt_gaussianGlobalVerticalProfile3D_top hLz
    (norm_waveVector_pos hkxy).ne' hH).const_mul _

/-- `C¹` vertical boundary derivative matching for `gaussianGlobalPotential3D` at `z = -L_z/2`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem hasDerivAt_z_gaussianGlobalPotential3D_bot {G Lz kx ky H : ℝ}
    (hLz : 0 < Lz) (hkxy : (kx, ky) ≠ (0, 0)) (hH : H ≠ 0) (x y : ℝ) :
    HasDerivAt (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z))
      (deriv (fun z ↦ gaussianPotential3D G Lz kx ky H (x, y, z)) (-Lz / 2)) (-Lz / 2) := by
  rw [show (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z)) =
    fun z ↦ (4 * π * G * Real.cos (kx * x) * Real.cos (ky * y)) *
      gaussianGlobalVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H z from
        funext fun z ↦ gaussianGlobalPotential3D_def G Lz kx ky H (x, y, z),
    show (fun z ↦ gaussianPotential3D G Lz kx ky H (x, y, z)) =
    fun z ↦ (4 * π * G * Real.cos (kx * x) * Real.cos (ky * y)) *
      gaussianVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H z from
        funext fun z ↦ gaussianPotential3D_def G Lz kx ky H (x, y, z),
    deriv_const_mul_field]
  exact (hasDerivAt_gaussianGlobalVerticalProfile3D_bot hLz
    (norm_waveVector_pos hkxy).ne' hH).const_mul _

/-- Interior 3D Poisson equation `∇²Φ_global = 4 π G ρ` for `z ∈ (-L_z/2, L_z/2)`
(`aa57659-25.tex`, Sect. 3.2, Eqs. (20)–(21)). -/
theorem laplacian3D_gaussianGlobalPotential3D_eq_poisson {G Lz kx ky H : ℝ} {p : ℝ × ℝ × ℝ}
    (hkxy : (kx, ky) ≠ (0, 0)) (hH : H ≠ 0) (hz : p.2.2 ∈ Ioo (-Lz / 2) (Lz / 2)) :
    laplacian3D (gaussianGlobalPotential3D G Lz kx ky H) p =
      4 * π * G * gaussianDensity3D Lz kx ky H p := by
  have hz_eq : (fun z' ↦ gaussianGlobalPotential3D G Lz kx ky H (p.1, p.2.1, z')) =ᶠ[nhds p.2.2]
      fun z' ↦ gaussianPotential3D G Lz kx ky H (p.1, p.2.1, z') := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with z' hz'
    exact gaussianGlobalPotential3D_eq_of_mem (Ioo_subset_Icc_self hz')
  rw [laplacian3D_def,
    show (fun x' ↦ gaussianGlobalPotential3D G Lz kx ky H (x', p.2.1, p.2.2)) =
      fun x' ↦ gaussianPotential3D G Lz kx ky H (x', p.2.1, p.2.2) from
        funext fun x' ↦ gaussianGlobalPotential3D_eq_of_mem (Ioo_subset_Icc_self hz),
    show (fun y' ↦ gaussianGlobalPotential3D G Lz kx ky H (p.1, y', p.2.2)) =
      fun y' ↦ gaussianPotential3D G Lz kx ky H (p.1, y', p.2.2) from
        funext fun y' ↦ gaussianGlobalPotential3D_eq_of_mem (Ioo_subset_Icc_self hz),
    hz_eq.deriv.deriv_eq, ← laplacian3D_def]
  exact laplacian3D_gaussianPotential3D hkxy hH (Ioo_subset_Icc_self hz)

/-- Upper vacuum 3D Laplace equation `∇²Φ_global = 0` for `z > L_z/2`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem laplacian3D_gaussianGlobalPotential3D_of_gt {G Lz kx ky H : ℝ} {p : ℝ × ℝ × ℝ}
    (hLz : 0 < Lz) (hz : Lz / 2 < p.2.2) :
    laplacian3D (gaussianGlobalPotential3D G Lz kx ky H) p = 0 := by
  set k : ℝ := √(kx ^ 2 + ky ^ 2)
  have hk_sq : k ^ 2 = kx ^ 2 + ky ^ 2 := Real.sq_sqrt (by positivity)
  have hv_eq : gaussianGlobalVerticalProfile3D Lz k H =ᶠ[nhds p.2.2] fun z' ↦
      gaussianVerticalProfile3D Lz k H (Lz / 2) * Real.exp ((-k) * z' + k * (Lz / 2)) := by
    filter_upwards [Ioi_mem_nhds hz] with z' hz'
    rw [gaussianGlobalVerticalProfile3D_eq_of_ge hLz hz'.le]; congr 1; ring
  have hdv2 : deriv2 (gaussianGlobalVerticalProfile3D Lz k H) p.2.2 =
      (kx ^ 2 + ky ^ 2) * gaussianGlobalVerticalProfile3D Lz k H p.2.2 := by
    rw [deriv2_apply, hv_eq.deriv.deriv_eq, ← deriv2_apply, deriv2_exp_linear, neg_sq, hk_sq,
      gaussianGlobalVerticalProfile3D_eq_of_ge hLz hz.le,
      show (-k) * p.2.2 + k * (Lz / 2) = -k * (p.2.2 - Lz / 2) by ring]
  rw [show gaussianGlobalPotential3D G Lz kx ky H = fun q ↦
    4 * π * G * Real.cos (kx * q.1) * Real.cos (ky * q.2.1) *
      gaussianGlobalVerticalProfile3D Lz k H q.2.2 from
        funext (gaussianGlobalPotential3D_def G Lz kx ky H),
    laplacian3D_cos_mul, hdv2]
  ring

/-- Lower vacuum 3D Laplace equation `∇²Φ_global = 0` for `z < -L_z/2`
(`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem laplacian3D_gaussianGlobalPotential3D_of_lt {G Lz kx ky H : ℝ} {p : ℝ × ℝ × ℝ}
    (hLz : 0 < Lz) (hz : p.2.2 < -Lz / 2) :
    laplacian3D (gaussianGlobalPotential3D G Lz kx ky H) p = 0 := by
  set k : ℝ := √(kx ^ 2 + ky ^ 2)
  have hk_sq : k ^ 2 = kx ^ 2 + ky ^ 2 := Real.sq_sqrt (by positivity)
  have hv_eq : gaussianGlobalVerticalProfile3D Lz k H =ᶠ[nhds p.2.2] fun z' ↦
      gaussianVerticalProfile3D Lz k H (-Lz / 2) * Real.exp (k * z' + k * (Lz / 2)) := by
    filter_upwards [Iio_mem_nhds hz] with z' hz'
    rw [gaussianGlobalVerticalProfile3D_eq_of_le hLz hz'.le]; congr 1; ring
  have hdv2 : deriv2 (gaussianGlobalVerticalProfile3D Lz k H) p.2.2 =
      (kx ^ 2 + ky ^ 2) * gaussianGlobalVerticalProfile3D Lz k H p.2.2 := by
    rw [deriv2_apply, hv_eq.deriv.deriv_eq, ← deriv2_apply, deriv2_exp_linear, hk_sq,
      gaussianGlobalVerticalProfile3D_eq_of_le hLz hz.le,
      show k * p.2.2 + k * (Lz / 2) = k * (p.2.2 + Lz / 2) by ring]
  rw [show gaussianGlobalPotential3D G Lz kx ky H = fun q ↦
    4 * π * G * Real.cos (kx * q.1) * Real.cos (ky * q.2.1) *
      gaussianGlobalVerticalProfile3D Lz k H q.2.2 from
        funext (gaussianGlobalPotential3D_def G Lz kx ky H),
    laplacian3D_cos_mul, hdv2]
  ring

/-- Exterior vacuum 3D Laplace equation `∇²Φ_global = 0` everywhere outside `z ∈ [-L_z/2, L_z/2]`
(`|z| > L_z/2`) (`aa57659-25.tex`, Sect. 3.2, lines 418–419). -/
theorem laplacian3D_gaussianGlobalPotential3D_of_lt_abs {G Lz kx ky H : ℝ} {p : ℝ × ℝ × ℝ}
    (hLz : 0 < Lz) (hz : Lz / 2 < |p.2.2|) :
    laplacian3D (gaussianGlobalPotential3D G Lz kx ky H) p = 0 := by
  rcases lt_abs.mp hz with hgt | hlt
  · exact laplacian3D_gaussianGlobalPotential3D_of_gt hLz hgt
  · exact laplacian3D_gaussianGlobalPotential3D_of_lt hLz (by linarith)

private lemma greenConvolution1D_helmholtz_exterior_eq {G Lz k : ℝ} {ρtilde : ℝ → ℝ} {z : ℝ}
    (hLz : 0 < Lz) (hk : k ≠ 0) :
    (Lz / 2 ≤ z → greenConvolution1D G Lz k ρtilde z =
      greenConvolution1D G Lz k ρtilde (Lz / 2) * Real.exp (-k * (z - Lz / 2))) ∧
    (z ≤ -Lz / 2 → greenConvolution1D G Lz k ρtilde z =
      greenConvolution1D G Lz k ρtilde (-Lz / 2) * Real.exp (k * (z + Lz / 2))) := by
  have hab : -Lz / 2 ≤ Lz / 2 := by linarith
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rw [greenConvolution1D_def, greenConvolution1D_def,
      show ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D k (z - z') * ρtilde z' =
        ∫ z' in (-Lz / 2)..(Lz / 2),
          Real.exp (-k * (z - Lz / 2)) * (helmholtzGreen1D k (Lz / 2 - z') * ρtilde z') from
        intervalIntegral.integral_congr fun z' hz' ↦ by
          rw [uIcc_of_le hab] at hz'
          rw [helmholtzGreen1D_of_ne_zero hk, helmholtzGreen1D_of_ne_zero hk,
            abs_of_nonneg (by linarith [hz'.2, hz]), abs_of_nonneg (sub_nonneg.mpr hz'.2)]
          calc -(1 / (2 * k)) * Real.exp (-k * (z - z')) * ρtilde z'
              = -(1 / (2 * k)) * (Real.exp (-k * (z - Lz / 2)) * Real.exp (-k * (Lz / 2 - z'))) *
                  ρtilde z' := by rw [← Real.exp_add]; congr 2; ring
            _ = _ := by ring,
      intervalIntegral.integral_const_mul]
    ring
  · rw [greenConvolution1D_def, greenConvolution1D_def,
      show ∫ z' in (-Lz / 2)..(Lz / 2), helmholtzGreen1D k (z - z') * ρtilde z' =
        ∫ z' in (-Lz / 2)..(Lz / 2),
          Real.exp (k * (z + Lz / 2)) * (helmholtzGreen1D k (-Lz / 2 - z') * ρtilde z') from
        intervalIntegral.integral_congr fun z' hz' ↦ by
          rw [uIcc_of_le hab] at hz'
          rw [helmholtzGreen1D_of_ne_zero hk, helmholtzGreen1D_of_ne_zero hk,
            abs_of_nonpos (by linarith [hz'.1, hz]), abs_of_nonpos (sub_nonpos.mpr hz'.1)]
          calc -(1 / (2 * k)) * Real.exp (-k * -(z - z')) * ρtilde z'
              = -(1 / (2 * k)) * (Real.exp (k * (z + Lz / 2)) * Real.exp (-k * -(-Lz / 2 - z'))) *
                  ρtilde z' := by rw [← Real.exp_add]; congr 2; ring
            _ = _ := by ring,
      intervalIntegral.integral_const_mul]
    ring

/-- Global equivalence on all of `ℝ × ℝ × ℝ` between `gaussianGlobalPotential3D` and the 1D
screened Helmholtz Green's function convolution (`aa57659-25.tex`, Sect. 3.2,
lines 418–419 & Eqs. (20)–(22)). -/
theorem gaussianGlobalPotential3D_eq_greenConvolution1D {G Lz kx ky H : ℝ} {p : ℝ × ℝ × ℝ}
    (hLz : 0 < Lz) (hH : H ≠ 0) (hkxy : (kx, ky) ≠ (0, 0)) :
    gaussianGlobalPotential3D G Lz kx ky H p =
      Real.cos (kx * p.1) * Real.cos (ky * p.2.1) *
        greenConvolution1D G Lz (√(kx ^ 2 + ky ^ 2))
          (fun z' ↦ Real.exp (-(1 / 2 : ℝ) * (z' / H) ^ 2)) p.2.2 := by
  by_cases hz : p.2.2 ∈ Icc (-Lz / 2) (Lz / 2)
  · rw [gaussianGlobalPotential3D_eq_of_mem hz,
      gaussianPotential3D_eq_greenConvolution1D hH hkxy hz]
  · have hab : -Lz / 2 ≤ Lz / 2 := by linarith
    have hext := greenConvolution1D_helmholtz_exterior_eq (G := G)
      (ρtilde := fun z' ↦ Real.exp (-(1 / 2 : ℝ) * (z' / H) ^ 2)) hLz
      (norm_waveVector_pos hkxy).ne' (z := p.2.2)
    by_cases hgt : Lz / 2 < p.2.2
    · have htop := gaussianPotential3D_eq_greenConvolution1D (G := G) (Lz := Lz) (kx := kx)
        (ky := ky) (H := H) (p := (p.1, p.2.1, Lz / 2)) hH hkxy (right_mem_Icc.mpr hab)
      rw [gaussianPotential3D_def] at htop
      rw [gaussianGlobalPotential3D_def, gaussianGlobalVerticalProfile3D_eq_of_ge hLz hgt.le,
        hext.1 hgt.le, ← mul_assoc, htop]
      ring
    · have hlt : p.2.2 < -Lz / 2 := by by_contra hge; exact hz ⟨not_lt.mp hge, not_lt.mp hgt⟩
      have hbot := gaussianPotential3D_eq_greenConvolution1D (G := G) (Lz := Lz) (kx := kx)
        (ky := ky) (H := H) (p := (p.1, p.2.1, -Lz / 2)) hH hkxy (left_mem_Icc.mpr hab)
      rw [gaussianPotential3D_def] at hbot
      rw [gaussianGlobalPotential3D_def, gaussianGlobalVerticalProfile3D_eq_of_le hLz hlt.le,
        hext.2 hlt.le, ← mul_assoc, hbot]
      ring

/-- Vacuum decay `V_global(z) → 0` as `z → +∞` for `0 < k`
(`aa57659-25.tex`, Sect. 3.2, line 419). -/
theorem tendsto_gaussianGlobalVerticalProfile3D_atTop {Lz k H : ℝ}
    (hLz : 0 < Lz) (hk : 0 < k) :
    Tendsto (gaussianGlobalVerticalProfile3D Lz k H) atTop (nhds 0) := by
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-k * (z - Lz / 2))) atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦ ?_)
    filter_upwards [eventually_ge_atTop (Lz / 2 - b / k)] with z hz
    have hsub : -(b / k) ≤ z - Lz / 2 := by linarith
    rw [← neg_div, div_le_iff₀ hk] at hsub
    linarith
  have hmul : Tendsto (fun z : ℝ ↦
      gaussianVerticalProfile3D Lz k H (Lz / 2) * Real.exp (-k * (z - Lz / 2))) atTop (nhds 0) := by
    simpa using hexp.const_mul (gaussianVerticalProfile3D Lz k H (Lz / 2))
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (Lz / 2)] with z hz
  exact (gaussianGlobalVerticalProfile3D_eq_of_ge hLz hz).symm

/-- Vacuum decay `V_global(z) → 0` as `z → -∞` for `0 < k`
(`aa57659-25.tex`, Sect. 3.2, line 419). -/
theorem tendsto_gaussianGlobalVerticalProfile3D_atBot {Lz k H : ℝ}
    (hLz : 0 < Lz) (hk : 0 < k) :
    Tendsto (gaussianGlobalVerticalProfile3D Lz k H) atBot (nhds 0) := by
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (k * (z + Lz / 2))) atBot (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦ ?_)
    filter_upwards [eventually_le_atBot (b / k - Lz / 2)] with z hz
    exact (le_div_iff₀' hk).mp (by linarith)
  have hmul : Tendsto (fun z : ℝ ↦
      gaussianVerticalProfile3D Lz k H (-Lz / 2) * Real.exp (k * (z + Lz / 2))) atBot (nhds 0) := by
    simpa using hexp.const_mul (gaussianVerticalProfile3D Lz k H (-Lz / 2))
  refine hmul.congr' ?_
  filter_upwards [eventually_le_atBot (-Lz / 2)] with z hz
  exact (gaussianGlobalVerticalProfile3D_eq_of_le hLz hz).symm

/-- Vertical vacuum decay `Φ_global(x, y, z) → 0` as `z → +∞`
(`aa57659-25.tex`, Sect. 3.2, line 419). -/
theorem tendsto_gaussianGlobalPotential3D_atTop {G Lz kx ky H : ℝ}
    (hLz : 0 < Lz) (hkxy : (kx, ky) ≠ (0, 0)) (x y : ℝ) :
    Tendsto (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z)) atTop (nhds 0) := by
  rw [show (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z)) =
    fun z ↦ (4 * π * G * Real.cos (kx * x) * Real.cos (ky * y)) *
      gaussianGlobalVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H z from
        funext fun z ↦ gaussianGlobalPotential3D_def G Lz kx ky H (x, y, z)]
  simpa using
    (tendsto_gaussianGlobalVerticalProfile3D_atTop (H := H) hLz
      (norm_waveVector_pos hkxy)).const_mul _

/-- Vertical vacuum decay `Φ_global(x, y, z) → 0` as `z → -∞`
(`aa57659-25.tex`, Sect. 3.2, line 419). -/
theorem tendsto_gaussianGlobalPotential3D_atBot {G Lz kx ky H : ℝ}
    (hLz : 0 < Lz) (hkxy : (kx, ky) ≠ (0, 0)) (x y : ℝ) :
    Tendsto (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z)) atBot (nhds 0) := by
  rw [show (fun z ↦ gaussianGlobalPotential3D G Lz kx ky H (x, y, z)) =
    fun z ↦ (4 * π * G * Real.cos (kx * x) * Real.cos (ky * y)) *
      gaussianGlobalVerticalProfile3D Lz (√(kx ^ 2 + ky ^ 2)) H z from
        funext fun z ↦ gaussianGlobalPotential3D_def G Lz kx ky H (x, y, z)]
  simpa using
    (tendsto_gaussianGlobalVerticalProfile3D_atBot (H := H) hLz
      (norm_waveVector_pos hkxy)).const_mul _


end Papers.arxiv_2510_10070
