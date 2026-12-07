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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Error Norms and Jeans Instability (`arXiv:2510.10070v2`)

Formalization of Sections 3.1, 3.3, and 3.4 (Equations (19), (23)–(25) & lines 482–484) of
S. Rendon Restrepo and O. Gressel, *"An efficient spectral Poisson solver for the nirvana-III code:
the shearing-box case with vertical vacuum boundary conditions"* (`arXiv:2510.10070v2`,
`A&A` 706, A65, 2026).

## Main declarations

* `relError_nonneg`, `relError_eq_zero_iff`, `l2RelError_nonneg`, `l2RelError_eq_zero_iff`:
  nonnegativity and definiteness of pointwise and normalized discrete `L₂` relative error norms.
* `jeans_dispersion_osc`, `jeansOscPeriod_eq_two_pi_div_omega`, `jeans_dispersion_collapse`,
  `jeansCollapseTime_spec`, `exists_jeans_regimes_nondegenerate`: Jeans critical wavelength,
  linearized 1D Jeans PDE, oscillatory period `T_osc` (`λ < λ_J`), gravitational collapse timescale
  `T_coll` (`λ > λ_J`), `cosh 1` e-folding growth criterion, and non-degenerate regime witnesses.
-/

public section

namespace Papers.arxiv_2510_10070

open MeasureTheory Set Real Filter

/-! ### Private Calculus Helpers -/

private lemma hasDerivAt_cos_mul (a x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (a * t)) (-a * Real.sin (a * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
    simpa [id_eq] using (hasDerivAt_id x).const_mul a
  exact ((Real.hasDerivAt_cos (a * x)).comp x hlin).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (a x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (a * t)) (a * Real.cos (a * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
    simpa [id_eq] using (hasDerivAt_id x).const_mul a
  exact ((Real.hasDerivAt_sin (a * x)).comp x hlin).congr_deriv (by ring)

private lemma deriv2_cos_mul (a x : ℝ) :
    deriv2 (fun t ↦ Real.cos (a * t)) x = -(a ^ 2) * Real.cos (a * x) := by
  rw [deriv2_apply, show deriv (fun t ↦ Real.cos (a * t)) = fun t ↦ -a * Real.sin (a * t)
    from funext fun t ↦ (hasDerivAt_cos_mul a t).deriv]
  exact (((hasDerivAt_sin_mul a x).const_mul (-a)).congr_deriv (by ring)).deriv

private lemma deriv2_cosh_mul (a x : ℝ) :
    deriv2 (fun t ↦ Real.cosh (a * t)) x = a ^ 2 * Real.cosh (a * x) := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun s ↦ a * s) a t := fun t ↦ by
    simpa [id_eq] using (hasDerivAt_id t).const_mul a
  rw [deriv2_apply, show deriv (fun t ↦ Real.cosh (a * t)) = fun t ↦ a * Real.sinh (a * t)
    from funext fun t ↦ (((Real.hasDerivAt_cosh (a * t)).comp t (hlin t)).congr_deriv
      (by ring)).deriv]
  exact ((((Real.hasDerivAt_sinh (a * x)).comp x (hlin x)).const_mul a).congr_deriv
    (by ring)).deriv

private lemma deriv2_const_mul_fn (α : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun u ↦ deriv (fun u' ↦ α * g u') u) t = α * deriv2 g t := by
  rw [show (fun u ↦ deriv (fun u' ↦ α * g u') u) = fun u ↦ α * deriv g u
    from funext fun u ↦ deriv_const_mul_field α, deriv_const_mul_field α, deriv2_apply]


/-! ### Sections 3.3 & 3.4 (Eqs. (19),
  (23)–(25) & lines 482–484): Error Norms and Jeans Instability -/

/-- Pointwise relative error `ε = |Φ_num - Φ_a| / |Φ_a|` is non-negative (`aa57659-25.tex`,
Sect. 3.1, Eq. (19)). -/
theorem relError_nonneg (Φnum Φa : ℝ) : 0 ≤ relError Φnum Φa := by
  rw [relError_def]; exact div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- For a nonzero analytic reference value `Φ_a ≠ 0`, the pointwise relative error vanishes if
and only if `Φ_num = Φ_a` (`aa57659-25.tex`, Sect. 3.1, Eq. (19)). -/
theorem relError_eq_zero_iff {Φnum Φa : ℝ} (hΦa : Φa ≠ 0) :
    relError Φnum Φa = 0 ↔ Φnum = Φa := by
  rw [relError_def, div_eq_zero_iff, abs_eq_zero, abs_eq_zero, sub_eq_zero]; simp [hΦa]

/-- Normalized discrete `L₂` relative error norm is non-negative for `0 ≤ N` (`aa57659-25.tex`,
Sect. 3.3, Eq. (23)). -/
theorem l2RelError_nonneg {ι : Type*} [Fintype ι] {N : ℝ} (hN : 0 ≤ N) (ε : ι → ℝ) :
    0 ≤ l2RelError N ε := by
  rw [l2RelError_def]; exact mul_nonneg (one_div_nonneg.mpr hN) (Real.sqrt_nonneg _)

/-- For `0 < N`, the normalized discrete `L₂` relative error norm vanishes if and only if
every grid error `ε_i` is zero (`aa57659-25.tex`, Sect. 3.3, Eq. (23)). -/
theorem l2RelError_eq_zero_iff {ι : Type*} [Fintype ι] {N : ℝ} (hN : 0 < N) (ε : ι → ℝ) :
    l2RelError N ε = 0 ↔ ∀ i, ε i = 0 := by
  rw [l2RelError_def, mul_eq_zero, or_iff_right (one_div_ne_zero hN.ne'),
    Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg (ε i)),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (ε i)]
  simp

private lemma jeansLength_sq {G ρ0 cs : ℝ} (hG : 0 < G) (hρ0 : 0 < ρ0) (hcs : 0 < cs) :
    (jeansLength G ρ0 cs) ^ 2 = π * cs ^ 2 / (G * ρ0) := by
  rw [jeansLength_def, Real.sq_sqrt (div_pos (mul_pos Real.pi_pos (sq_pos_of_pos hcs))
    (mul_pos hG hρ0)).le]

private lemma jeansLength_pos {G ρ0 cs : ℝ} (hG : 0 < G) (hρ0 : 0 < ρ0) (hcs : 0 < cs) :
    0 < jeansLength G ρ0 cs := by
  rw [jeansLength_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos Real.pi_pos (sq_pos_of_pos hcs)) (mul_pos hG hρ0))

private lemma jeans_osc_freq_sq_pos {G ρ0 cs lam : ℝ}
    (hG : 0 < G) (hρ0 : 0 < ρ0) (hcs : 0 < cs) (hlam : 0 < lam)
    (hstable : lam < jeansLength G ρ0 cs) :
    0 < cs ^ 2 * (2 * π / lam) ^ 2 - 4 * π * G * ρ0 := by
  have hGR : 0 < G * ρ0 := mul_pos hG hρ0
  have hlamJ_pos := jeansLength_pos hG hρ0 hcs
  have hlamJ_sq := jeansLength_sq hG hρ0 hcs
  have hmul : lam ^ 2 * (G * ρ0) < π * cs ^ 2 := (lt_div_iff₀ hGR).mp (by nlinarith)
  have hpi_mul : 4 * π * G * ρ0 * lam ^ 2 < cs ^ 2 * (2 * π) ^ 2 := by nlinarith [Real.pi_pos]
  rw [sub_pos, div_pow, ← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hlam)]
  linarith

private lemma jeans_collapse_rate_sq_pos {G ρ0 cs lam : ℝ}
    (hG : 0 < G) (hρ0 : 0 < ρ0) (hcs : 0 < cs) (hlam : 0 < lam)
    (hunstable : jeansLength G ρ0 cs < lam) :
    0 < 4 * π * G * ρ0 - cs ^ 2 * (2 * π / lam) ^ 2 := by
  have hGR : 0 < G * ρ0 := mul_pos hG hρ0
  have hlamJ_pos := jeansLength_pos hG hρ0 hcs
  have hlamJ_sq := jeansLength_sq hG hρ0 hcs
  have hmul : π * cs ^ 2 < lam ^ 2 * (G * ρ0) := (div_lt_iff₀ hGR).mp (by nlinarith)
  have hpi_mul : cs ^ 2 * (2 * π) ^ 2 < 4 * π * G * ρ0 * lam ^ 2 := by nlinarith [Real.pi_pos]
  rw [sub_pos, div_pow, ← mul_div_assoc, div_lt_iff₀ (sq_pos_of_pos hlam)]
  linarith

private lemma deriv2_jeans_spatial (A ρ0 lam c x : ℝ) :
    deriv2 (fun y ↦ A * ρ0 * Real.cos (2 * π * y / lam) * c) x =
      -((2 * π / lam) ^ 2) * (A * ρ0 * Real.cos (2 * π * x / lam) * c) := by
  rw [show (fun y ↦ A * ρ0 * Real.cos (2 * π * y / lam) * c) =
    fun y ↦ (A * ρ0 * c) * Real.cos ((2 * π / lam) * y) from funext fun y ↦ by ring,
    deriv2_apply, deriv2_const_mul_fn, deriv2_cos_mul]
  ring

/-- Stable Jeans regime (`λ < λ_J`): positive oscillation frequency
`ω = √(c_s² (2π/λ)² - 4 π G ρ₀)`, initial density profile connection `ρ₀ + δρ(x, 0) = ρ(x)`,
harmonic oscillator ODE `∂_t² δρ + ω² δρ = 0`, and full linearized 1D Jeans PDE
`∂_t² δρ - c_s² ∂_x² δρ = 4 π G ρ₀ δρ`
(`aa57659-25.tex`, Sect. 3.4, Eqs. (24)–(25) & line 482). -/
theorem jeans_dispersion_osc {G ρ0 cs lam : ℝ} (A x t : ℝ)
    (hG : 0 < G) (hρ0 : 0 < ρ0) (hcs : 0 < cs) (hlam : 0 < lam)
    (hstable : lam < jeansLength G ρ0 cs) :
    let ω := √(cs ^ 2 * (2 * π / lam) ^ 2 - 4 * π * G * ρ0)
    let δρ : ℝ → ℝ → ℝ := fun x' s ↦ A * ρ0 * Real.cos (2 * π * x' / lam) * Real.cos (ω * s)
    0 < ω ∧
      ρ0 + δρ x 0 = jeansDensity ρ0 A lam x ∧
      deriv2 (fun s ↦ δρ x s) t + ω ^ 2 * δρ x t = 0 ∧
      deriv2 (fun s ↦ δρ x s) t - cs ^ 2 * deriv2 (fun y ↦ δρ y t) x =
        4 * π * G * ρ0 * δρ x t := by
  intro ω δρ
  have hω2_pos := jeans_osc_freq_sq_pos hG hρ0 hcs hlam hstable
  have hω_sq : ω ^ 2 = cs ^ 2 * (2 * π / lam) ^ 2 - 4 * π * G * ρ0 := Real.sq_sqrt hω2_pos.le
  have ht_deriv2 : deriv2 (fun s ↦ δρ x s) t = -(ω ^ 2) * δρ x t := by
    dsimp only [δρ]; rw [deriv2_apply, deriv2_const_mul_fn, deriv2_cos_mul]; ring
  have hx_deriv2 : deriv2 (fun y ↦ δρ y t) x = -((2 * π / lam) ^ 2) * δρ x t :=
    deriv2_jeans_spatial A ρ0 lam (Real.cos (ω * t)) x
  refine ⟨Real.sqrt_pos.mpr hω2_pos, ?_, ?_, ?_⟩
  · dsimp only [δρ]; rw [mul_zero, Real.cos_zero, jeansDensity_def]; ring
  · rw [ht_deriv2]; ring
  · rw [ht_deriv2, hx_deriv2]
    calc -(ω ^ 2) * δρ x t - cs ^ 2 * (-((2 * π / lam) ^ 2) * δρ x t)
        = (cs ^ 2 * (2 * π / lam) ^ 2 - ω ^ 2) * δρ x t := by ring
      _ = _ := by rw [hω_sq]; ring

/-- Identification of the Jeans oscillation period `T_osc = 2 π / ω` in the stable regime
`λ < λ_J` (`aa57659-25.tex`, Sect. 3.4, Eq. (25) & line 482). -/
theorem jeansOscPeriod_eq_two_pi_div_omega {G ρ0 cs lam : ℝ}
    (hG : 0 < G) (hρ0 : 0 < ρ0) (hcs : 0 < cs) (hlam : 0 < lam)
    (hstable : lam < jeansLength G ρ0 cs) :
    let ω := √(cs ^ 2 * (2 * π / lam) ^ 2 - 4 * π * G * ρ0)
    2 * π / ω = jeansOscPeriod G ρ0 lam (jeansLength G ρ0 cs) := by
  intro ω
  have hω2_pos := jeans_osc_freq_sq_pos hG hρ0 hcs hlam hstable
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hω2_pos
  have hGR : 0 < G * ρ0 := mul_pos hG hρ0
  have hlamJ_pos := jeansLength_pos hG hρ0 hcs
  have hlamJ_sq := jeansLength_sq hG hρ0 hcs
  have hdiff_pos : 0 < (jeansLength G ρ0 cs) ^ 2 - lam ^ 2 := by nlinarith
  have hT_nonneg : 0 ≤ jeansOscPeriod G ρ0 lam (jeansLength G ρ0 cs) := by
    rw [jeansOscPeriod_def]; positivity
  have hLHS_nonneg : 0 ≤ 2 * π / ω := by positivity
  have hsq_eq : (2 * π / ω) ^ 2 = (jeansOscPeriod G ρ0 lam (jeansLength G ρ0 cs)) ^ 2 := by
    rw [jeansOscPeriod_def, div_pow, mul_pow, mul_pow, div_pow,
      Real.sq_sqrt (div_pos Real.pi_pos hGR).le, Real.sq_sqrt hdiff_pos.le,
      Real.sq_sqrt hω2_pos.le, hlamJ_sq]
    have hdiff_ne : π * cs ^ 2 / (G * ρ0) - lam ^ 2 ≠ 0 := by linarith
    field_simp [hlam.ne', hGR.ne', hdiff_ne, hω2_pos.ne']
    rw [show 2 ^ 2 * π * cs ^ 2 - lam ^ 2 * 4 * G * ρ0 = 4 * (π * cs ^ 2 - lam ^ 2 * G * ρ0)
      by ring, show (2 : ℝ) ^ 2 = 4 by norm_num, div_mul_eq_div_div,
      div_self (by norm_num : (4 : ℝ) ≠ 0)]
  nlinarith

/-- Unstable Jeans regime (`λ > λ_J`): positive growth rate
`γ = √(4 π G ρ₀ - c_s² (2π/λ)²)`, initial density profile connection `ρ₀ + δρ(x, 0) = ρ(x)`,
hyperbolic growth ODE `∂_t² δρ - γ² δρ = 0`, and full linearized 1D Jeans PDE
`∂_t² δρ - c_s² ∂_x² δρ = 4 π G ρ₀ δρ`
(`aa57659-25.tex`, Sect. 3.4, Eqs. (24)–(25) & line 482). -/
theorem jeans_dispersion_collapse {G ρ0 cs lam : ℝ} (A x t : ℝ)
    (hG : 0 < G) (hρ0 : 0 < ρ0) (hcs : 0 < cs) (hlam : 0 < lam)
    (hunstable : jeansLength G ρ0 cs < lam) :
    let γ := √(4 * π * G * ρ0 - cs ^ 2 * (2 * π / lam) ^ 2)
    let δρ : ℝ → ℝ → ℝ := fun x' s ↦ A * ρ0 * Real.cos (2 * π * x' / lam) * Real.cosh (γ * s)
    0 < γ ∧
      ρ0 + δρ x 0 = jeansDensity ρ0 A lam x ∧
      deriv2 (fun s ↦ δρ x s) t - γ ^ 2 * δρ x t = 0 ∧
      deriv2 (fun s ↦ δρ x s) t - cs ^ 2 * deriv2 (fun y ↦ δρ y t) x =
        4 * π * G * ρ0 * δρ x t := by
  intro γ δρ
  have hγ2_pos := jeans_collapse_rate_sq_pos hG hρ0 hcs hlam hunstable
  have hγ_sq : γ ^ 2 = 4 * π * G * ρ0 - cs ^ 2 * (2 * π / lam) ^ 2 := Real.sq_sqrt hγ2_pos.le
  have ht_deriv2 : deriv2 (fun s ↦ δρ x s) t = γ ^ 2 * δρ x t := by
    dsimp only [δρ]; rw [deriv2_apply, deriv2_const_mul_fn, deriv2_cosh_mul]; ring
  have hx_deriv2 : deriv2 (fun y ↦ δρ y t) x = -((2 * π / lam) ^ 2) * δρ x t :=
    deriv2_jeans_spatial A ρ0 lam (Real.cosh (γ * t)) x
  refine ⟨Real.sqrt_pos.mpr hγ2_pos, ?_, ?_, ?_⟩
  · dsimp only [δρ]; rw [mul_zero, Real.cosh_zero, jeansDensity_def]; ring
  · rw [ht_deriv2]; ring
  · rw [ht_deriv2, hx_deriv2]
    calc γ ^ 2 * δρ x t - cs ^ 2 * (-((2 * π / lam) ^ 2) * δρ x t)
        = (γ ^ 2 + cs ^ 2 * (2 * π / lam) ^ 2) * δρ x t := by ring
      _ = _ := by rw [hγ_sq]; ring

/-- Identification of the Jeans gravitational collapse timescale `T_coll = 1 / γ` and the
`cosh 1` peak-density growth criterion `A ρ₀ cosh(γ T_coll) = A ρ₀ cosh 1` for `λ > λ_J`
(`aa57659-25.tex`, Sect. 3.4, Eq. (25) & lines 482–483). -/
theorem jeansCollapseTime_spec {G ρ0 cs lam : ℝ} (A : ℝ)
    (hG : 0 < G) (hρ0 : 0 < ρ0) (hcs : 0 < cs) (hlam : 0 < lam)
    (hunstable : jeansLength G ρ0 cs < lam) :
    let γ := √(4 * π * G * ρ0 - cs ^ 2 * (2 * π / lam) ^ 2)
    1 / γ = jeansCollapseTime G ρ0 lam (jeansLength G ρ0 cs) ∧
      A * ρ0 * Real.cosh (γ * jeansCollapseTime G ρ0 lam (jeansLength G ρ0 cs)) =
        A * ρ0 * Real.cosh 1 := by
  intro γ
  have hγ2_pos := jeans_collapse_rate_sq_pos hG hρ0 hcs hlam hunstable
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hγ2_pos
  have hGR : 0 < G * ρ0 := mul_pos hG hρ0
  have hlamJ_pos := jeansLength_pos hG hρ0 hcs
  have hlamJ_sq := jeansLength_sq hG hρ0 hcs
  have hdiff_pos : 0 < lam ^ 2 - (jeansLength G ρ0 cs) ^ 2 := by nlinarith
  have hT_nonneg : 0 ≤ jeansCollapseTime G ρ0 lam (jeansLength G ρ0 cs) := by
    rw [jeansCollapseTime_def]; positivity
  have hLHS_nonneg : 0 ≤ 1 / γ := by positivity
  have hsq_eq : (1 / γ) ^ 2 = (jeansCollapseTime G ρ0 lam (jeansLength G ρ0 cs)) ^ 2 := by
    rw [jeansCollapseTime_def, div_pow, mul_pow, div_pow,
      Real.sq_sqrt (div_pos zero_lt_one (by positivity)).le,
      Real.sq_sqrt hdiff_pos.le, Real.sq_sqrt hγ2_pos.le, hlamJ_sq]
    have hdiff_ne : lam ^ 2 - π * cs ^ 2 / (G * ρ0) ≠ 0 := by linarith
    field_simp [hlam.ne', hGR.ne', hdiff_ne, hγ2_pos.ne']
    rw [show 4 * G * ρ0 * lam ^ 2 - π * cs ^ 2 * 2 ^ 2 = 4 * (G * ρ0 * lam ^ 2 - π * cs ^ 2)
      by ring, div_mul_eq_div_div, div_self (by norm_num : (4 : ℝ) ≠ 0)]
  have hT_eq : 1 / γ = jeansCollapseTime G ρ0 lam (jeansLength G ρ0 cs) := by nlinarith
  exact ⟨hT_eq, by rw [← hT_eq, mul_one_div_cancel hγ_pos.ne']⟩

/-- Non-degeneracy witness: both the oscillatory regime (`0 < λ < λ_J`) and the collapsing
regime (`λ_J < λ`) are inhabited by positive physical parameters `(G, ρ₀, c_s, λ)`
(`aa57659-25.tex`, Sect. 3.4, Eq. (25) & lines 482–484). -/
theorem exists_jeans_regimes_nondegenerate :
    (∃ G ρ0 cs lam : ℝ,
      0 < G ∧ 0 < ρ0 ∧ 0 < cs ∧ 0 < lam ∧ lam < jeansLength G ρ0 cs) ∧
    (∃ G ρ0 cs lam : ℝ,
      0 < G ∧ 0 < ρ0 ∧ 0 < cs ∧ 0 < lam ∧ jeansLength G ρ0 cs < lam) := by
  refine ⟨⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩,
    ⟨1, 1, 1, 2, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, ?_⟩⟩
  · rw [jeansLength_def]
    simpa using Real.sqrt_lt_sqrt zero_le_one
      (by nlinarith [Real.pi_gt_three] : (1 : ℝ) < π * 1 ^ 2 / (1 * 1))
  · rw [jeansLength_def]
    have hsqrt := Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith [Real.pi_lt_four] : π * (1 : ℝ) ^ 2 / (1 * 1) < 2 ^ 2)
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using hsqrt


end Papers.arxiv_2510_10070
