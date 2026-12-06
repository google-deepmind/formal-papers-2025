module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2512_23946.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Critical Viscosity Thresholds and Variational Attainment on $\tilde{H}^2((-1, 1))$
Explicit formulas, positivity, $2 \times 2$ spectral bounds, and variational attainment for
$\mu_c(k, \Xi)$ and $\mu_c(\Xi)$ on `H2ZeroSlab` under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2512_23946.muCritK`, `Papers.arxiv_2512_23946.muCrit`,
  `Papers.arxiv_2512_23946.muCritK_pos`, `Papers.arxiv_2512_23946.muCrit_pos`,
  `Papers.arxiv_2512_23946.eigMax2`, `Papers.arxiv_2512_23946.quadForm2_le_eigMax2`,
  `Papers.arxiv_2512_23946.exists_quadForm2_eq_eigMax2`.
* `Papers.arxiv_2512_23946.boundary_quadratic_le_muCritK_mul_energy`,
  `Papers.arxiv_2512_23946.exists_extremal_muCritK`, `Papers.arxiv_2512_23946.muCritK_eq_sSup`,
  `Papers.arxiv_2512_23946.boundary_quadratic_le_muCrit_mul_energy`,
  `Papers.arxiv_2512_23946.exists_extremal_muCrit`, `Papers.arxiv_2512_23946.muCrit_eq_sSup`.

## Source correspondence
- Proposition 2.1(1) & (3) (`Navier-revision.tex`,
  `arXiv:2512.23946v2`, `\label{PropMuC}`, lines 230–266, Eqs. `\eqref{MuC_kMax}`, `\eqref{EqMuC}`):
  all main declarations above.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_23946
open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### Explicit formulas, positivity, and $2 \times 2$ symmetric quadratic forms -/

/-- Critical viscosity threshold $\mu_c(k, \Xi)$ for $k > 0$ and $\Xi = (\xi_-, \xi_+)$. -/
def muCritK (k : ℝ) (Ξ : ℝ × ℝ) : ℝ :=
  let s := Real.sinh (2 * k); let c := Real.cosh (2 * k)
  ((s * c - 2 * k) * (Ξ.2 + Ξ.1) + Real.sqrt ((s - 2 * k * c) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
    s ^ 2 * (s ^ 2 - 4 * k ^ 2) * (Ξ.2 - Ξ.1) ^ 2)) / (4 * k * s ^ 2)
theorem muCritK_def (k : ℝ) (Ξ : ℝ × ℝ) :
    muCritK k Ξ = ((Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k) * (Ξ.2 + Ξ.1) +
      Real.sqrt ((Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
        Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) * (Ξ.2 - Ξ.1) ^ 2)) /
      (4 * k * Real.sinh (2 * k) ^ 2) := by rfl

/-- Zero-wavenumber critical viscosity threshold $\mu_c(\Xi)$ for $\Xi = (\xi_-, \xi_+)$. -/
def muCrit (Ξ : ℝ × ℝ) : ℝ := (Ξ.2 + Ξ.1 + Real.sqrt (Ξ.2 ^ 2 - Ξ.2 * Ξ.1 + Ξ.1 ^ 2)) / 3
theorem muCrit_def (Ξ : ℝ × ℝ) :
    muCrit Ξ = (Ξ.2 + Ξ.1 + Real.sqrt (Ξ.2 ^ 2 - Ξ.2 * Ξ.1 + Ξ.1 ^ 2)) / 3 := by rfl
private lemma sinh_gt_of_pos {t : ℝ} (ht : 0 < t) : t < Real.sinh t := by
  have hmono : StrictMonoOn (fun s ↦ Real.sinh s - s) (Icc 0 t) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 t) (Real.continuous_sinh.sub continuous_id).continuousOn
      fun x hx ↦ by
        rw [interior_Icc] at hx
        have hd : HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh x - 1) x :=
          (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
        rw [hd.deriv]; linarith [Real.one_lt_cosh.mpr hx.1.ne']
  simpa using hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht

private lemma muCritK_radicand_sub_sq (k : ℝ) (Ξ : ℝ × ℝ) :
    ((Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
        Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) * (Ξ.2 - Ξ.1) ^ 2) -
      ((Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k) * (Ξ.2 + Ξ.1)) ^ 2 =
      -4 * Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) * (Ξ.1 * Ξ.2) := by
  linear_combination (4 * k ^ 2 - Real.sinh (2 * k) ^ 2) * (Ξ.2 + Ξ.1) ^ 2 *
    Real.cosh_sq_sub_sinh_sq (2 * k)

private lemma muCritK_eq_zero_of_nonpos {k : ℝ} {Ξ : ℝ × ℝ} (hk : 0 < k)
    (h1 : Ξ.1 ≤ 0) (h2 : Ξ.2 ≤ 0) (hz : Ξ.1 = 0 ∨ Ξ.2 = 0) : muCritK k Ξ = 0 := by
  have hsc : 0 < Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k := by
    nlinarith [sinh_gt_of_pos (by linarith : 0 < 2 * k),
      Real.one_lt_cosh.mpr (by linarith : 2 * k ≠ 0)]
  have hmul : Ξ.1 * Ξ.2 = 0 := hz.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have hsub : ((Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
      Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) * (Ξ.2 - Ξ.1) ^ 2) =
      (-((Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k) * (Ξ.2 + Ξ.1))) ^ 2 := by
    have hr := muCritK_radicand_sub_sq k Ξ; rw [hmul] at hr; linarith
  have hnonneg : 0 ≤ -((Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k) * (Ξ.2 + Ξ.1)) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hsc.le (by linarith))
  rw [muCritK_def, hsub, Real.sqrt_sq hnonneg]; simp [zero_div]

/-- Strict positivity of $\mu_c(k, \Xi)$ for $k > 0$ and $\xi_- > 0 \lor \xi_+ > 0$. -/
theorem muCritK_pos {k : ℝ} {Ξ : ℝ × ℝ} (hk : 0 < k) (hΞ : 0 < Ξ.1 ∨ 0 < Ξ.2) :
    0 < muCritK k Ξ := by
  have hsh : 2 * k < Real.sinh (2 * k) := sinh_gt_of_pos (by linarith)
  have hsc : 0 < Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k := by
    nlinarith [Real.one_lt_cosh.mpr (by linarith : 2 * k ≠ 0)]
  have hs4 : 0 < Real.sinh (2 * k) ^ 2 - 4 * k ^ 2 := by nlinarith
  have hsh_pos : 0 < Real.sinh (2 * k) := by linarith
  rw [muCritK_def]
  refine div_pos ?_ (by positivity)
  by_cases hsum : 0 < Ξ.1 + Ξ.2
  · have hsq := Real.sqrt_nonneg ((Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) ^ 2 *
      (Ξ.2 + Ξ.1) ^ 2 + Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) *
      (Ξ.2 - Ξ.1) ^ 2)
    nlinarith
  · push Not at hsum
    have hprod : Ξ.1 * Ξ.2 < 0 := by rcases hΞ with h | h <;> nlinarith
    have hlt : (-((Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k) * (Ξ.2 + Ξ.1))) ^ 2 <
        (Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
          Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) * (Ξ.2 - Ξ.1) ^ 2 := by
      have hr := muCritK_radicand_sub_sq k Ξ
      nlinarith [mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hsh_pos) hs4) hprod]
    linarith [Real.lt_sqrt_of_sq_lt hlt]

/-- Nonnegativity of $\mu_c(k, \Xi)$ for $k > 0$ and $\xi_- \ge 0 \lor \xi_+ \ge 0$. -/
theorem muCritK_nonneg {k : ℝ} {Ξ : ℝ × ℝ} (hk : 0 < k) (hΞ : 0 ≤ Ξ.1 ∨ 0 ≤ Ξ.2) :
    0 ≤ muCritK k Ξ := by
  by_cases hpos : 0 < Ξ.1 ∨ 0 < Ξ.2
  · exact (muCritK_pos hk hpos).le
  · push Not at hpos
    have hz : Ξ.1 = 0 ∨ Ξ.2 = 0 := hΞ.elim (fun h ↦ Or.inl (le_antisymm hpos.1 h))
      (fun h ↦ Or.inr (le_antisymm hpos.2 h))
    exact (muCritK_eq_zero_of_nonpos hk hpos.1 hpos.2 hz).ge

/-- Strict positivity of $\mu_c(\Xi)$ for $\xi_- > 0 \lor \xi_+ > 0$. -/
theorem muCrit_pos {Ξ : ℝ × ℝ} (hΞ : 0 < Ξ.1 ∨ 0 < Ξ.2) : 0 < muCrit Ξ := by
  dsimp [muCrit]
  by_cases hsum : 0 < Ξ.1 + Ξ.2
  · linarith [Real.sqrt_nonneg (Ξ.2 ^ 2 - Ξ.2 * Ξ.1 + Ξ.1 ^ 2)]
  · push Not at hsum
    have hprod : Ξ.1 * Ξ.2 < 0 := by rcases hΞ with h | h <;> nlinarith
    have hlt : (-(Ξ.2 + Ξ.1)) ^ 2 < Ξ.2 ^ 2 - Ξ.2 * Ξ.1 + Ξ.1 ^ 2 := by nlinarith
    linarith [Real.lt_sqrt_of_sq_lt hlt]

/-- Nonnegativity of $\mu_c(\Xi)$ for $\xi_- \ge 0 \lor \xi_+ \ge 0$. -/
theorem muCrit_nonneg {Ξ : ℝ × ℝ} (hΞ : 0 ≤ Ξ.1 ∨ 0 ≤ Ξ.2) : 0 ≤ muCrit Ξ := by
  by_cases hpos : 0 < Ξ.1 ∨ 0 < Ξ.2
  · exact (muCrit_pos hpos).le
  · push Not at hpos
    have hz : Ξ.1 = 0 ∨ Ξ.2 = 0 := hΞ.elim (fun h ↦ Or.inl (le_antisymm hpos.1 h))
      (fun h ↦ Or.inr (le_antisymm hpos.2 h))
    have hmul : Ξ.1 * Ξ.2 = 0 := hz.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    have hsq : Ξ.2 ^ 2 - Ξ.2 * Ξ.1 + Ξ.1 ^ 2 = (-(Ξ.2 + Ξ.1)) ^ 2 := by linarith
    rw [muCrit_def, hsq, Real.sqrt_sq (by linarith)]; ring_nf; rfl

/-- Principal eigenvalue $\frac{1}{2}(a + d + \sqrt{(a - d)^2 + 4b^2})$ of the symmetric
$2 \times 2$ matrix $\begin{pmatrix} a & b \\ b & d \end{pmatrix}$. -/
def eigMax2 (a b d : ℝ) : ℝ := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
theorem eigMax2_def (a b d : ℝ) :
    eigMax2 a b d = (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2 := by rfl

/-- Sharp spectral upper bound for a real symmetric $2 \times 2$ quadratic form. -/
theorem quadForm2_le_eigMax2 (a b d y₁ y₂ : ℝ) :
    a * y₁ ^ 2 + 2 * b * y₁ * y₂ + d * y₂ ^ 2 ≤ eigMax2 a b d * (y₁ ^ 2 + y₂ ^ 2) := by
  set R := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hdiff : (R - (a - d)) * (R + (a - d)) = 4 * b ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ (a - d) ^ 2 + 4 * b ^ 2 by positivity); linarith
  have hR_abs := (Real.sqrt_sq_eq_abs (a - d)).symm ▸ Real.sqrt_le_sqrt
    (by linarith [sq_nonneg b] : (a - d) ^ 2 ≤ (a - d) ^ 2 + 4 * b ^ 2)
  have hquad : 0 ≤ (R - (a - d)) * y₁ ^ 2 - 4 * b * y₁ * y₂ + (R + (a - d)) * y₂ ^ 2 := by
    rcases eq_or_lt_of_le (by linarith [(abs_le.mp hR_abs).2] : 0 ≤ R - (a - d)) with hz | hpos
    · have hb0 : b = 0 := by
        have h4 : 4 * b ^ 2 = 0 := by rw [← hdiff, ← hz, zero_mul]
        nlinarith [sq_nonneg b]
      rw [← hz, hb0]; nlinarith [sq_nonneg y₂, (abs_le.mp hR_abs).1]
    · have hid : (R - (a - d)) * ((R - (a - d)) * y₁ ^ 2 - 4 * b * y₁ * y₂ +
          (R + (a - d)) * y₂ ^ 2) = ((R - (a - d)) * y₁ - 2 * b * y₂) ^ 2 := by
        linear_combination y₂ ^ 2 * hdiff
      nlinarith [sq_nonneg ((R - (a - d)) * y₁ - 2 * b * y₂)]
  dsimp [eigMax2]; linarith

/-- Existence of a nonzero eigenvector $(y_1, y_2)$ attaining `eigMax2 a b d`. -/
theorem exists_quadForm2_eq_eigMax2 (a b d : ℝ) :
    ∃ y₁ y₂ : ℝ, (y₁ ≠ 0 ∨ y₂ ≠ 0) ∧
      a * y₁ ^ 2 + 2 * b * y₁ * y₂ + d * y₂ ^ 2 = eigMax2 a b d * (y₁ ^ 2 + y₂ ^ 2) := by
  set R := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hdiff : (R - (a - d)) * (R + (a - d)) = 4 * b ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ (a - d) ^ 2 + 4 * b ^ 2 by positivity); linarith
  rcases eq_or_lt_of_le (Real.sqrt_nonneg ((a - d) ^ 2 + 4 * b ^ 2)) with hR0 | _
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    have had : a = d := by nlinarith [sq_nonneg (a - d), sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b]
    dsimp [eigMax2, R]; rw [← hR0, had, hb0]; ring
  · by_cases hle : a - d ≤ 0
    · refine ⟨2 * b, R - (a - d), Or.inr (by linarith), ?_⟩
      dsimp [eigMax2]; linear_combination -(R - (a - d)) / 2 * hdiff
    · push Not at hle; refine ⟨R + (a - d), 2 * b, Or.inl (by linarith), ?_⟩
      dsimp [eigMax2]; linear_combination -(R + (a - d)) / 2 * hdiff

private lemma eq_sSup_of_le_and_exists {E Q : H2ZeroSlab → ℝ} {m : ℝ}
    (hpos : ∀ {u}, u ≠ 0 → 0 < E u) (hle : ∀ u, Q u ≤ m * E u) (hex : ∃ u, u ≠ 0 ∧ Q u = m * E u) :
    m = sSup {r : ℝ | ∃ u : H2ZeroSlab, u ≠ 0 ∧ r = Q u / E u} := by
  symm; rcases hex with ⟨u₀, hu₀_ne, hu₀_eq⟩
  have hrat : m = Q u₀ / E u₀ := (eq_div_iff (hpos hu₀_ne).ne').mpr hu₀_eq.symm
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨m, u₀, hu₀_ne, hrat⟩
    (fun r ⟨u, hu_ne, hr⟩ ↦ hr ▸ (div_le_iff₀ (hpos hu_ne)).mpr (hle u))
    (fun w hw ↦ ⟨m, ⟨u₀, hu₀_ne, hrat⟩, hw⟩)

/-! ### `H2ZeroSlab` boundary identities and integration by parts -/

private lemma ii_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable f volume (-1) 1 := ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hf
private lemma intOn_Ioo {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Ioo (-1 : ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp (hf.intervalIntegrable (-1) 1)
private lemma intervalIntegrable_deriv2_full (u : H2ZeroSlab) :
    IntervalIntegrable (u.deriv2Lp : ℝ → ℝ) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
    ((Lp.memLp u.deriv2Lp).integrable one_le_two)
private lemma intervalIntegrable_deriv2_sq (u : H2ZeroSlab) :
    IntervalIntegrable (fun t ↦ ((u.deriv2Lp : ℝ → ℝ) t) ^ 2) volume (-1) 1 := by
  have h2 : Integrable (fun t ↦ ((u.deriv2Lp : ℝ → ℝ) t) ^ 2) slabMeasure1D := by
    simpa [Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp u.deriv2Lp).integrable_norm_rpow (by norm_num) (by norm_num)
  rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
private lemma integral_deriv2_sq_pos {u : H2ZeroSlab} (hu : u ≠ 0) :
    0 < ∫ x in (-1 : ℝ)..1, ((u.deriv2Lp : ℝ → ℝ) x) ^ 2 := by
  rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) fun h0 ↦
    (H2ZeroSlab.deriv2Lp_ne_zero_iff.mpr hu) <| Lp.ext <| by
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
          (intervalIntegrable_deriv2_sq u))).mp h0.symm
      filter_upwards [hae, Lp.coeFn_zero ℝ 2 slabMeasure1D] with x hx hz
      rw [hz, Pi.zero_apply]; exact sq_eq_zero_iff.mp hx
private lemma deriv2_lin_ae (c₁ c₂ : ℝ) (u₁ u₂ : H2ZeroSlab) :
    ∀ᵐ t ∂slabMeasure1D, ((c₁ • u₁ + c₂ • u₂).deriv2Lp : ℝ → ℝ) t =
      c₁ * (u₁.deriv2Lp : ℝ → ℝ) t + c₂ * (u₂.deriv2Lp : ℝ → ℝ) t := by
  rw [H2ZeroSlab.deriv2Lp_add, H2ZeroSlab.deriv2Lp_smul, H2ZeroSlab.deriv2Lp_smul]
  filter_upwards [Lp.coeFn_add (c₁ • u₁.deriv2Lp) (c₂ • u₂.deriv2Lp),
    Lp.coeFn_smul c₁ u₁.deriv2Lp, Lp.coeFn_smul c₂ u₂.deriv2Lp] with t h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]; rfl
private lemma integral_deriv2_mul_prim_eq (u : H2ZeroSlab) {ψ : ℝ → ℝ} (hcψ : Continuous ψ) :
    ∫ t in (-1 : ℝ)..1, (u.deriv2Lp : ℝ → ℝ) t * (∫ s in (-1 : ℝ)..t, ψ s) =
      ∫ s in (-1 : ℝ)..1, (u.deriv 1 - u.deriv s) * ψ s := by
  let g : ℝ → ℝ := u.deriv2Lp
  let f : ℝ → ℝ → ℝ := fun s t ↦ if s ≤ t then g t * ψ s else 0
  have hF_int : Integrable (Function.uncurry f) (slabMeasure1D.prod slabMeasure1D) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hcψ.continuousOn with ⟨C, hC⟩
    have hbdd : ∀ᵐ p ∂(slabMeasure1D.prod slabMeasure1D), ‖ψ p.1‖ ≤ C := by
      rw [MeasureTheory.Measure.prod_restrict,
        ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
      exact Filter.Eventually.of_forall fun p hp ↦ hC p.1 (Ioo_subset_Icc_self hp.1)
    exact ((((Lp.memLp u.deriv2Lp).integrable one_le_two).comp_snd (μ := slabMeasure1D)).bdd_mul
      ((intOn_Ioo hcψ).comp_fst (ν := slabMeasure1D)).aestronglyMeasurable hbdd
      |>.congr (Filter.Eventually.of_forall fun p ↦ mul_comm (ψ p.1) (g p.2))
      |>.indicator (measurableSet_le measurable_fst measurable_snd)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hL : (∫ s, ∫ t, f s t ∂slabMeasure1D ∂slabMeasure1D) =
      ∫ s in (-1 : ℝ)..1, (u.deriv 1 - u.deriv s) * ψ s := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hind : (∫ t in Ioo (-1 : ℝ) 1, f s t) = ψ s * ∫ t in Ioo (-1 : ℝ) 1 ∩ Ici s, g t := by
      rw [← setIntegral_indicator measurableSet_Ici, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall
        fun t ↦ by simp [f, Set.indicator, mul_comm])
    dsimp [g] at hind ⊢
    rw [hind, show Ioo (-1 : ℝ) 1 ∩ Ici s = Ico s 1 from Set.ext fun t ↦
        ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans_le h.1, h.2⟩, h.1⟩⟩,
      MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2.le,
      u.integral_deriv2_eq_deriv_sub (Ioo_subset_Icc_self hs) (by norm_num), mul_comm]
  have hR : (∫ t, ∫ s, f s t ∂slabMeasure1D ∂slabMeasure1D) =
      ∫ t in (-1 : ℝ)..1, g t * (∫ s in (-1 : ℝ)..t, ψ s) := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hind : (∫ s in Ioo (-1 : ℝ) 1, f s t) = g t * ∫ s in Ioo (-1 : ℝ) 1 ∩ Iic t, ψ s := by
      rw [← setIntegral_indicator measurableSet_Iic, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by simp [f, Set.indicator])
    rw [hind, show Ioo (-1 : ℝ) 1 ∩ Iic t = Ioc (-1 : ℝ) t from Set.ext fun s ↦
        ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_lt ht.2⟩, h.2⟩⟩,
      intervalIntegral.integral_of_le ht.1.le]
  dsimp [g] at hR; rw [← hR, ← MeasureTheory.integral_integral_swap hF_int, hL]
private lemma val_eq_integral_deriv (u : H2ZeroSlab) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∫ s in (-1 : ℝ)..x, u.deriv s = u.val x := by
  rw [H2ZeroSlab.val_def, H1ZeroSlab.val_apply_of_mem hx]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp u.deriv_ae_eq_derivLp,
    volume.ae_ne x] with s hs hne hsI
  rw [uIoc_of_le hx.1] at hsI; exact hs ⟨hsI.1, (lt_of_le_of_ne hsI.2 hne).trans_le hx.2⟩
private lemma integral_mul_deriv2_eq_deriv_add (u : H2ZeroSlab) :
    ∫ t in (-1 : ℝ)..1, t * (u.deriv2Lp : ℝ → ℝ) t = u.deriv 1 + u.deriv (-1) := by
  have h := integral_deriv2_mul_prim_eq u (continuous_const (y := (1 : ℝ)))
  have hg_ii := intervalIntegrable_deriv2_full u
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [show (fun t ↦ (u.deriv2Lp : ℝ → ℝ) t * ((t - -1) * 1)) =
        fun t ↦ id t * (u.deriv2Lp : ℝ → ℝ) t + (u.deriv2Lp : ℝ → ℝ) t by ext; simp; ring,
    intervalIntegral.integral_add (hg_ii.continuousOn_mul continuousOn_id) hg_ii,
    show (fun s ↦ (u.deriv 1 - u.deriv s) * 1) = fun s ↦ u.deriv 1 - u.deriv s by ext; ring,
    intervalIntegral.integral_sub (f := fun _ ↦ u.deriv 1) (g := u.deriv)
      intervalIntegrable_const (ii_Icc u.continuousOn_deriv),
    intervalIntegral.integral_const, val_eq_integral_deriv u (by norm_num), u.val_one] at h
  simp only [id_eq, smul_eq_mul] at h
  linarith [u.integral_deriv2_eq_deriv_sub (s := -1) (x := 1) (by norm_num) (by norm_num)]
private lemma integral_deriv_mul_eq_neg_val_mul (u : H2ZeroSlab) {w w' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt w (w' x) x) (hc' : Continuous w') :
    ∫ x in (-1 : ℝ)..1, u.deriv x * w x = -∫ x in (-1 : ℝ)..1, u.val x * w' x := by
  let dExt : ℝ → ℝ := fun x ↦ u.deriv (max (-1) (min 1 x))
  have hdExt_cont : Continuous dExt := u.continuousOn_deriv.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun x ↦
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let v : ℝ → ℝ := fun x ↦ ∫ s in (-1 : ℝ)..x, dExt s
  have hv_eq : EqOn v u.val (Icc (-1 : ℝ) 1) := fun x hx ↦ by
    rw [← val_eq_integral_deriv u hx]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs; simp [dExt, min_eq_right (hs.2.trans hx.2), max_eq_right hs.1]
  have hv_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt v (u.deriv x) x := fun x hx ↦ by
    simpa [dExt, min_eq_right hx.2, max_eq_right hx.1] using
      (intervalIntegral.integral_hasStrictDerivAt_right (hdExt_cont.intervalIntegrable (-1) x)
        (hdExt_cont.stronglyMeasurableAtFilter _ _) hdExt_cont.continuousAt).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
    (fun x hx ↦ hv_deriv x (by rwa [uIcc_of_le (by norm_num)] at hx)) (fun x _ ↦ hd x)
    (ii_Icc u.continuousOn_deriv) (hc'.intervalIntegrable (-1) 1)
  have hL : ∫ x in (-1 : ℝ)..1, v x * w' x = ∫ x in (-1 : ℝ)..1, u.val x * w' x :=
    intervalIntegral.integral_congr fun x hx ↦ by rw [uIcc_of_le (by norm_num)] at hx; rw [hv_eq hx]
  rw [hL, hv_eq (by norm_num), hv_eq (by norm_num), u.val_one, u.val_neg_one] at hibp; linarith
private lemma h2Inner_of_smooth (k : ℝ) (u : H2ZeroSlab) {w w1 w2 w3 w4 : ℝ → ℝ}
    (hd1 : ∀ x, HasDerivAt w (w1 x) x) (hd2 : ∀ x, HasDerivAt w1 (w2 x) x)
    (hd3 : ∀ x, HasDerivAt w2 (w3 x) x) (hd4 : ∀ x, HasDerivAt w3 (w4 x) x)
    (hc4 : Continuous w4) (heq : ∀ x, w4 x - 2 * k ^ 2 * w2 x + k ^ 4 * w x = 0) :
    ∫ x in (-1 : ℝ)..1,
        ((u.deriv2Lp : ℝ → ℝ) x * w2 x + 2 * k ^ 2 * u.deriv x * w1 x + k ^ 4 * u.val x * w x) =
      u.deriv 1 * w2 1 - u.deriv (-1) * w2 (-1) := by
  have hc3 : Continuous w3 := continuous_iff_continuousAt.mpr fun x ↦ (hd4 x).continuousAt
  have hc2 : Continuous w2 := continuous_iff_continuousAt.mpr fun x ↦ (hd3 x).continuousAt
  have hc1 : Continuous w1 := continuous_iff_continuousAt.mpr fun x ↦ (hd2 x).continuousAt
  have hc0 : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hd1 x).continuousAt
  have hg_ii := intervalIntegrable_deriv2_full u
  have hw3_prim : ∀ t, ∫ s in (-1 : ℝ)..t, w3 s = w2 t - w2 (-1) := fun t ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd3 s) (hc3.intervalIntegrable _ _)
  have h_ibp3 : ∫ t in (-1 : ℝ)..1, (u.deriv2Lp : ℝ → ℝ) t * w2 t =
      u.deriv 1 * w2 1 - u.deriv (-1) * w2 (-1) + ∫ x in (-1 : ℝ)..1, u.val x * w4 x := by
    rw [show (fun t ↦ (u.deriv2Lp : ℝ → ℝ) t * w2 t) = fun t ↦
          w2 (-1) * (u.deriv2Lp : ℝ → ℝ) t + (u.deriv2Lp : ℝ → ℝ) t * (∫ s in (-1 : ℝ)..t, w3 s)
          by ext t; rw [hw3_prim t]; ring,
      intervalIntegral.integral_add (hg_ii.const_mul _)
        (hg_ii.mul_continuousOn ((hc2.sub continuous_const).congr
          fun t ↦ (hw3_prim t).symm).continuousOn),
      intervalIntegral.integral_const_mul, integral_deriv2_mul_prim_eq u hc3,
      show (fun s ↦ (u.deriv 1 - u.deriv s) * w3 s) =
        fun s ↦ u.deriv 1 * w3 s - u.deriv s * w3 s by ext; ring,
      intervalIntegral.integral_sub (f := fun s ↦ u.deriv 1 * w3 s) (g := fun s ↦ u.deriv s * w3 s)
        ((hc3.intervalIntegrable (-1) 1).const_mul _)
        (ii_Icc (u.continuousOn_deriv.mul hc3.continuousOn)),
      intervalIntegral.integral_const_mul, hw3_prim 1,
      integral_deriv_mul_eq_neg_val_mul u hd4 hc4,
      u.integral_deriv2_eq_deriv_sub (s := -1) (x := 1) (by norm_num) (by norm_num)]; ring
  have h1 := hg_ii.mul_continuousOn hc2.continuousOn
  have h2 := (ii_Icc (u.continuousOn_deriv.mul hc1.continuousOn)).const_mul (2 * k ^ 2)
  have h3 := (ii_Icc (u.continuousOn_val.mul hc0.continuousOn)).const_mul (k ^ 4)
  have h4 := (ii_Icc (u.continuousOn_val.mul hc2.continuousOn)).const_mul (2 * k ^ 2)
  have h5 := (ii_Icc (u.continuousOn_val.mul hc0.continuousOn)).const_mul (k ^ 4)
  dsimp only [Pi.mul_apply] at h2 h3 h4 h5
  rw [show (fun x ↦ (u.deriv2Lp : ℝ → ℝ) x * w2 x +
        2 * k ^ 2 * u.deriv x * w1 x + k ^ 4 * u.val x * w x) =
      fun x ↦ ((u.deriv2Lp : ℝ → ℝ) x * w2 x + (2 * k ^ 2) * (u.deriv x * w1 x)) +
        (k ^ 4) * (u.val x * w x) by ext; ring,
    intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_deriv_mul_eq_neg_val_mul u hd2 hc2, h_ibp3,
    show (fun x ↦ u.val x * w4 x) = fun x ↦ (2 * k ^ 2) * (u.val x * w2 x) -
      (k ^ 4) * (u.val x * w x) by ext x; linear_combination u.val x * heq x,
    intervalIntegral.integral_sub h4 h5,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

/-! ### $H^2_k$ orthogonal decomposition and variational formula for $\mu_c(k, \Xi)$ -/

private def h2Inner (k : ℝ) (u v : H2ZeroSlab) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ((u.deriv2Lp : ℝ → ℝ) x * (v.deriv2Lp : ℝ → ℝ) x +
    2 * k ^ 2 * u.deriv x * v.deriv x + k ^ 4 * u.val x * v.val x)
private def h2Energy (k : ℝ) (u : H2ZeroSlab) : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    ((u.deriv2Lp : ℝ → ℝ) x ^ 2 + 2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2)
private lemma h2Energy_nonneg (k : ℝ) (u : H2ZeroSlab) : 0 ≤ h2Energy k u :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
private lemma h2Energy_pos_of_ne (k : ℝ) {u : H2ZeroSlab} (hu : u ≠ 0) : 0 < h2Energy k u := by
  have h1 := intervalIntegrable_deriv2_sq u
  have h2 := ((ii_Icc (u.continuousOn_deriv.pow 2)).const_mul (2 * k ^ 2)).add
    ((ii_Icc (u.continuousOn_val.pow 2)).const_mul (k ^ 4))
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at h2
  have hsplit : h2Energy k u = (∫ x in (-1 : ℝ)..1, (u.deriv2Lp : ℝ → ℝ) x ^ 2) +
      ∫ x in (-1 : ℝ)..1, (2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2) := by
    rw [h2Energy, ← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hrem : 0 ≤ ∫ x in (-1 : ℝ)..1, (2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  linarith [integral_deriv2_sq_pos hu]

private abbrev hypA (α β k x : ℝ) : ℝ := α * Real.cosh (k * x) + β * Real.sinh (k * x)
private abbrev hypB (α β k x : ℝ) : ℝ := α * Real.sinh (k * x) + β * Real.cosh (k * x)
private def wBasisR (α β k : ℝ) : ℝ :=
  (α * Real.cosh k + β * Real.sinh k) / (α * Real.sinh k + β * Real.cosh k)
private def wBasisFn (α β k x : ℝ) : ℝ := x * hypA α β k x - wBasisR α β k * hypB α β k x
private def wBasisD1 (α β k x : ℝ) : ℝ :=
  (1 - k * wBasisR α β k) * hypA α β k x + k * x * hypB α β k x
private def wBasisD2 (α β k x : ℝ) : ℝ :=
  k * (2 - k * wBasisR α β k) * hypB α β k x + k ^ 2 * x * hypA α β k x
private def wBasisD3 (α β k x : ℝ) : ℝ :=
  k ^ 2 * (3 - k * wBasisR α β k) * hypA α β k x + k ^ 3 * x * hypB α β k x
private def wBasisD4 (α β k x : ℝ) : ℝ :=
  k ^ 3 * (4 - k * wBasisR α β k) * hypB α β k x + k ^ 4 * x * hypA α β k x
private lemma wBasis_derivs (α β k x : ℝ) :
    HasDerivAt (wBasisFn α β k) (wBasisD1 α β k x) x ∧
    HasDerivAt (wBasisD1 α β k) (wBasisD2 α β k x) x ∧
    HasDerivAt (wBasisD2 α β k) (wBasisD3 α β k x) x ∧
    HasDerivAt (wBasisD3 α β k) (wBasisD4 α β k x) x := by
  have hkx : HasDerivAt (fun t : ℝ ↦ k * t) k x := by simpa using (hasDerivAt_id x).const_mul k
  have he1 : HasDerivAt (hypA α β k) (k * hypB α β k x) x :=
    ((hkx.cosh.const_mul α).add (hkx.sinh.const_mul β)).congr_deriv (by ring)
  have he2 : HasDerivAt (hypB α β k) (k * hypA α β k x) x :=
    ((hkx.sinh.const_mul α).add (hkx.cosh.const_mul β)).congr_deriv (by ring)
  refine ⟨(((hasDerivAt_id x).mul he1).sub (he2.const_mul _)).congr_deriv
      (by dsimp [wBasisD1]; ring),
    ((he1.const_mul _).add (((hasDerivAt_id x).const_mul k).mul he2)).congr_deriv
      (by dsimp [wBasisD2]; ring),
    ((he2.const_mul _).add (((hasDerivAt_id x).const_mul (k ^ 2)).mul he1)).congr_deriv
      (by dsimp [wBasisD3]; ring),
    ((he1.const_mul _).add (((hasDerivAt_id x).const_mul (k ^ 3)).mul he2)).congr_deriv
      (by dsimp [wBasisD4]; ring)⟩
private lemma contDiff_wBasisFn (α β k : ℝ) : ContDiff ℝ 2 (wBasisFn α β k) := by
  unfold wBasisFn hypA hypB; fun_prop
private lemma ofContDiff2_deriv2_ae {w w1 w2 : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hm1 : w (-1) = 0) (h1 : w 1 = 0) (hd1 : ∀ x, HasDerivAt w (w1 x) x)
    (hd2 : ∀ x, HasDerivAt w1 (w2 x) x) :
    ((H2ZeroSlab.ofContDiff2 hw hm1 h1).deriv2Lp : ℝ → ℝ) =ᵐ[slabMeasure1D] w2 := by
  filter_upwards [H2ZeroSlab.deriv2Lp_ofContDiff2_ae hw hm1 h1] with x hx
  rw [hx, show deriv w = w1 from funext fun t ↦ (hd1 t).deriv, (hd2 x).deriv]
private lemma wBasis_props {α β σ k : ℝ}
    (hD : 0 < α * Real.sinh k + β * Real.cosh k)
    (hparA : hypA α β k (-1) = σ * (α * Real.cosh k + β * Real.sinh k))
    (hparB : hypB α β k (-1) = -σ * (α * Real.sinh k + β * Real.cosh k))
    (hsq : (α * Real.cosh k + β * Real.sinh k) ^ 2 -
      (α * Real.sinh k + β * Real.cosh k) ^ 2 = σ)
    (h2k : 2 * (α * Real.cosh k + β * Real.sinh k) *
      (α * Real.sinh k + β * Real.cosh k) = Real.sinh (2 * k))
    (hσ : σ ^ 2 = 1) (hnum : 0 < Real.sinh (2 * k) - 2 * σ * k) :
    ∃ u₀ : H2ZeroSlab,
      u₀.deriv 1 = (Real.sinh (2 * k) - 2 * σ * k) / (2 * (α * Real.sinh k + β * Real.cosh k)) ∧
      u₀.deriv (-1) = σ * u₀.deriv 1 ∧ 0 < u₀.deriv 1 ∧
      (∀ u : H2ZeroSlab, h2Inner k u u₀ =
        2 * k * (α * Real.sinh k + β * Real.cosh k) * (u.deriv 1 + σ * u.deriv (-1))) ∧
      h2Energy k u₀ = 4 * k * (α * Real.sinh k + β * Real.cosh k) * u₀.deriv 1 := by
  set D := α * Real.sinh k + β * Real.cosh k with hD_def
  set A := α * Real.cosh k + β * Real.sinh k with hA_def
  have hA1 : hypA α β k 1 = A := by simp [hypA, hA_def]
  have hB1 : hypB α β k 1 = D := by simp [hypB, hD_def]
  have hR : wBasisR α β k = A / D := by rw [wBasisR, ← hA_def, ← hD_def]
  have hm1 : wBasisFn α β k (-1) = 0 := by
    rw [wBasisFn, hparA, hparB, hR, show (-1 : ℝ) * (σ * A) - A / D * (-σ * D) =
      -σ * A + σ * (A / D * D) by ring, div_mul_cancel₀ _ hD.ne']; ring
  have h1 : wBasisFn α β k 1 = 0 := by
    rw [wBasisFn, hA1, hB1, hR, div_mul_cancel₀ _ hD.ne']; ring
  let u₀ := H2ZeroSlab.ofContDiff2 (contDiff_wBasisFn α β k) hm1 h1
  have hae := ofContDiff2_deriv2_ae (contDiff_wBasisFn α β k) hm1 h1
    (fun x ↦ (wBasis_derivs α β k x).1) (fun x ↦ (wBasis_derivs α β k x).2.1)
  have hval : ∀ x ∈ Icc (-1 : ℝ) 1, u₀.val x = wBasisFn α β k x := fun _ hx ↦
    H2ZeroSlab.val_ofContDiff2 _ hm1 h1 hx
  have hderiv : ∀ x ∈ Icc (-1 : ℝ) 1, u₀.deriv x = wBasisD1 α β k x := fun x hx ↦
    (H2ZeroSlab.deriv_ofContDiff2 _ hm1 h1 hx).trans (wBasis_derivs α β k x).1.deriv
  have hd1_1 : wBasisD1 α β k 1 = (Real.sinh (2 * k) - 2 * σ * k) / (2 * D) := by
    rw [wBasisD1, hA1, hB1, hR, eq_div_iff (mul_ne_zero two_ne_zero hD.ne'),
      show ((1 - k * (A / D)) * A + k * 1 * D) * (2 * D) =
        2 * A * D - 2 * k * A * (A / D * D) + 2 * k * D ^ 2 by ring,
      div_mul_cancel₀ _ hD.ne', show 2 * A * D - 2 * k * A * A + 2 * k * D ^ 2 =
        2 * A * D - 2 * k * (A ^ 2 - D ^ 2) by ring, h2k, hsq]; ring
  have hd1_m1 : wBasisD1 α β k (-1) = σ * wBasisD1 α β k 1 := by
    rw [wBasisD1, wBasisD1, hparA, hparB, hA1, hB1]; ring
  have hd2_1 : wBasisD2 α β k 1 = 2 * k * D := by
    rw [wBasisD2, hA1, hB1, hR, show k * (2 - k * (A / D)) * D + k ^ 2 * 1 * A =
      2 * k * D - k ^ 2 * (A / D * D) + k ^ 2 * A by ring, div_mul_cancel₀ _ hD.ne']; ring
  have hd2_m1 : wBasisD2 α β k (-1) = -2 * σ * k * D := by
    rw [wBasisD2, hparA, hparB, hR, show k * (2 - k * (A / D)) * (-σ * D) +
      k ^ 2 * (-1) * (σ * A) = -2 * σ * k * D + σ * k ^ 2 * (A / D * D) - σ * k ^ 2 * A by ring,
      div_mul_cancel₀ _ hD.ne']; ring
  have hinner : ∀ u : H2ZeroSlab, h2Inner k u u₀ = 2 * k * D * (u.deriv 1 + σ * u.deriv (-1)) := by
    intro u
    rw [h2Inner, intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hae_int : ∀ᵐ x ∂slabMeasure1D,
        ((u.deriv2Lp : ℝ → ℝ) x * (u₀.deriv2Lp : ℝ → ℝ) x +
          2 * k ^ 2 * u.deriv x * u₀.deriv x + k ^ 4 * u.val x * u₀.val x) =
        ((u.deriv2Lp : ℝ → ℝ) x * wBasisD2 α β k x +
          2 * k ^ 2 * u.deriv x * wBasisD1 α β k x + k ^ 4 * u.val x * wBasisFn α β k x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with x hx h2
      rw [h2, hval x (Ioo_subset_Icc_self hx), hderiv x (Ioo_subset_Icc_self hx)]
    rw [integral_congr_ae hae_int, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num),
      h2Inner_of_smooth k u (fun x ↦ (wBasis_derivs α β k x).1)
        (fun x ↦ (wBasis_derivs α β k x).2.1) (fun x ↦ (wBasis_derivs α β k x).2.2.1)
        (fun x ↦ (wBasis_derivs α β k x).2.2.2) (by unfold wBasisD4; fun_prop)
        (fun x ↦ by dsimp [wBasisD4, wBasisD2, wBasisFn]; ring), hd2_1, hd2_m1]; ring
  refine ⟨u₀, by rw [hderiv 1 (by norm_num), hd1_1],
    by rw [hderiv (-1) (by norm_num), hderiv 1 (by norm_num), hd1_m1],
    by rw [hderiv 1 (by norm_num), hd1_1]; exact div_pos hnum (by positivity), hinner, ?_⟩
  rw [show h2Energy k u₀ = h2Inner k u₀ u₀ from intervalIntegral.integral_congr fun _ _ ↦ by ring,
    hinner, hderiv (-1) (by norm_num), hderiv 1 (by norm_num), hd1_m1]
  linear_combination 2 * k * D * wBasisD1 α β k 1 * hσ
private lemma h2Inner_symm (k : ℝ) (u v : H2ZeroSlab) : h2Inner k u v = h2Inner k v u :=
  intervalIntegral.integral_congr fun _ _ ↦ by ring
private lemma h2Inner_lin_left (k c₁ c₂ : ℝ) (u₁ u₂ v : H2ZeroSlab) :
    h2Inner k (c₁ • u₁ + c₂ • u₂) v = c₁ * h2Inner k u₁ v + c₂ * h2Inner k u₂ v := by
  have hint : ∀ w : H2ZeroSlab,
      Integrable (fun x ↦ ((w.deriv2Lp : ℝ → ℝ) x * (v.deriv2Lp : ℝ → ℝ) x +
        2 * k ^ 2 * w.deriv x * v.deriv x + k ^ 4 * w.val x * v.val x)) slabMeasure1D := fun w ↦
    ((((Lp.memLp w.deriv2Lp).mul (Lp.memLp v.deriv2Lp)).integrable le_rfl).add
      ((ii_Icc ((continuousOn_const.mul w.continuousOn_deriv).mul v.continuousOn_deriv)).1.mono_set
        Ioo_subset_Ioc_self)).add
      ((ii_Icc ((continuousOn_const.mul w.continuousOn_val).mul v.continuousOn_val)).1.mono_set
        Ioo_subset_Ioc_self)
  rw [h2Inner, h2Inner, h2Inner, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint u₁).const_mul c₁) ((hint u₂).const_mul c₂)]
  refine integral_congr_ae ?_; filter_upwards [deriv2_lin_ae c₁ c₂ u₁ u₂] with x hg
  rw [hg, H2ZeroSlab.deriv_add, H2ZeroSlab.deriv_smul, H2ZeroSlab.deriv_smul,
    H2ZeroSlab.val_add, H2ZeroSlab.val_smul, H2ZeroSlab.val_smul]; ring
private lemma h2Inner_lin_right (k c₁ c₂ : ℝ) (u v₁ v₂ : H2ZeroSlab) :
    h2Inner k u (c₁ • v₁ + c₂ • v₂) = c₁ * h2Inner k u v₁ + c₂ * h2Inner k u v₂ := by
  rw [h2Inner_symm, h2Inner_lin_left, h2Inner_symm k v₁, h2Inner_symm k v₂]
private lemma h2Energy_linComb {k : ℝ} (ψ u₁ u₂ : H2ZeroSlab) (h12 : h2Inner k u₁ u₂ = 0)
    (hψ_1 : h2Inner k ψ u₁ = 0) (hψ_2 : h2Inner k ψ u₂ = 0) (c₁ c₂ : ℝ) :
    h2Energy k (ψ + (c₁ • u₁ + c₂ • u₂)) =
      h2Energy k ψ + c₁ ^ 2 * h2Energy k u₁ + c₂ ^ 2 * h2Energy k u₂ := by
  have heq : ∀ u : H2ZeroSlab, h2Energy k u = h2Inner k u u := fun u ↦
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [show ψ + (c₁ • u₁ + c₂ • u₂) = (1 : ℝ) • ψ + (1 : ℝ) • (c₁ • u₁ + c₂ • u₂) by simp,
    heq, heq ψ, heq u₁, heq u₂, h2Inner_lin_left, h2Inner_lin_right k 1 1 ψ,
    h2Inner_lin_right k c₁ c₂ ψ, h2Inner_lin_left k c₁ c₂ u₁ u₂, h2Inner_lin_right k 1 1 u₁,
    h2Inner_lin_right k c₁ c₂ u₁, h2Inner_lin_right k 1 1 u₂, h2Inner_lin_right k c₁ c₂ u₂,
    hψ_1, hψ_2, h12, h2Inner_symm k u₁ ψ, h2Inner_symm k u₂ ψ, h2Inner_symm k u₂ u₁,
    hψ_1, hψ_2, h12]; ring
private lemma exists_ortho_basis {k : ℝ} (hk : 0 < k) :
    ∃ u₁ u₂ : H2ZeroSlab,
      u₁.deriv 1 = (Real.sinh (2 * k) - 2 * k) / (2 * Real.sinh k) ∧ u₁.deriv (-1) = u₁.deriv 1 ∧
      0 < u₁.deriv 1 ∧
      (∀ u : H2ZeroSlab, h2Inner k u u₁ = 2 * k * Real.sinh k * (u.deriv 1 + u.deriv (-1))) ∧
      h2Energy k u₁ = 4 * k * Real.sinh k * u₁.deriv 1 ∧
      u₂.deriv 1 = (Real.sinh (2 * k) + 2 * k) / (2 * Real.cosh k) ∧ u₂.deriv (-1) = -u₂.deriv 1 ∧
      0 < u₂.deriv 1 ∧
      (∀ u : H2ZeroSlab, h2Inner k u u₂ = 2 * k * Real.cosh k * (u.deriv 1 - u.deriv (-1))) ∧
      h2Energy k u₂ = 4 * k * Real.cosh k * u₂.deriv 1 := by
  have h1 := wBasis_props (α := 1) (β := 0) (σ := 1) (by simpa using Real.sinh_pos_iff.mpr hk)
    (by simp [hypA, Real.cosh_neg]) (by simp [hypB, Real.sinh_neg])
    (by linarith [Real.cosh_sq_sub_sinh_sq k]) (by linarith [Real.sinh_two_mul k])
    (by norm_num) (by linarith [sinh_gt_of_pos (by linarith : 0 < 2 * k)])
  have h2 := wBasis_props (α := 0) (β := 1) (σ := -1) (by simpa using Real.cosh_pos k)
    (by simp [hypA, Real.sinh_neg]) (by simp [hypB, Real.cosh_neg])
    (by linarith [Real.cosh_sq_sub_sinh_sq k]) (by linarith [Real.sinh_two_mul k])
    (by norm_num) (by linarith [sinh_gt_of_pos (by linarith : 0 < 2 * k)])
  simp only [one_mul, zero_mul, add_zero, zero_add, neg_mul, mul_one] at h1 h2
  rcases h1 with ⟨u₁, h1a, h1b, h1c, h1d, h1e⟩; rcases h2 with ⟨u₂, h2a, h2b, h2c, h2d, h2e⟩
  refine ⟨u₁, u₂, by simpa using h1a, h1b, h1c, h1d, h1e, by simpa using h2a, h2b, h2c,
    fun u ↦ by simpa [sub_eq_add_neg] using h2d u, h2e⟩
private lemma muCritK_eq_eigMax2 {k : ℝ} (hk : 0 < k) (Ξ : ℝ × ℝ) {u₁ u₂ : H2ZeroSlab}
    (hd1 : u₁.deriv 1 = (Real.sinh (2 * k) - 2 * k) / (2 * Real.sinh k)) (hd1_pos : 0 < u₁.deriv 1)
    (he1 : h2Energy k u₁ = 4 * k * Real.sinh k * u₁.deriv 1)
    (hd2 : u₂.deriv 1 = (Real.sinh (2 * k) + 2 * k) / (2 * Real.cosh k)) (hd2_pos : 0 < u₂.deriv 1)
    (he2 : h2Energy k u₂ = 4 * k * Real.cosh k * u₂.deriv 1) :
    muCritK k Ξ = eigMax2
      ((Ξ.2 + Ξ.1) * (u₁.deriv 1) ^ 2 / h2Energy k u₁)
      ((Ξ.2 - Ξ.1) * (u₁.deriv 1 * u₂.deriv 1) / Real.sqrt (h2Energy k u₁ * h2Energy k u₂))
      ((Ξ.2 + Ξ.1) * (u₂.deriv 1) ^ 2 / h2Energy k u₂) := by
  have hshk : Real.sinh k ≠ 0 := (Real.sinh_pos_iff.mpr hk).ne'
  have hchk : Real.cosh k ≠ 0 := (Real.cosh_pos k).ne'
  have hsh2k : Real.sinh (2 * k) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  have ha : (Ξ.2 + Ξ.1) * (u₁.deriv 1) ^ 2 / h2Energy k u₁ =
      (Ξ.2 + Ξ.1) * (Real.sinh (2 * k) - 2 * k) / (8 * k * Real.sinh k ^ 2) := by
    rw [he1, hd1]; field_simp [hk.ne', hshk, hd1_pos.ne']; ring
  have hd : (Ξ.2 + Ξ.1) * (u₂.deriv 1) ^ 2 / h2Energy k u₂ =
      (Ξ.2 + Ξ.1) * (Real.sinh (2 * k) + 2 * k) / (8 * k * Real.cosh k ^ 2) := by
    rw [he2, hd2]; field_simp [hk.ne', hchk, hd2_pos.ne']; ring
  have hb_sq : ((Ξ.2 - Ξ.1) * (u₁.deriv 1 * u₂.deriv 1) /
      Real.sqrt (h2Energy k u₁ * h2Energy k u₂)) ^ 2 =
      (Ξ.2 - Ξ.1) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) /
        (16 * k ^ 2 * Real.sinh (2 * k) ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by rw [he1, he2]; positivity), he1, he2, hd1, hd2,
      Real.sinh_two_mul k]
    field_simp [hk.ne', hshk, hchk, hd1_pos.ne', hd2_pos.ne']; ring
  dsimp [eigMax2, muCritK]; rw [ha, hd, hb_sq]
  have hid2 : Real.cosh k ^ 2 = Real.sinh k ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq k]
  have had_add : (Ξ.2 + Ξ.1) * (Real.sinh (2 * k) - 2 * k) / (8 * k * Real.sinh k ^ 2) +
      (Ξ.2 + Ξ.1) * (Real.sinh (2 * k) + 2 * k) / (8 * k * Real.cosh k ^ 2) =
      (Real.sinh (2 * k) * Real.cosh (2 * k) - 2 * k) * (Ξ.2 + Ξ.1) /
        (2 * k * Real.sinh (2 * k) ^ 2) := by
    rw [Real.sinh_two_mul k, Real.cosh_two_mul k]
    field_simp [hk.ne', hshk, hchk]; simp [hid2]; ring
  have had_sub : (Ξ.2 + Ξ.1) * (Real.sinh (2 * k) - 2 * k) / (8 * k * Real.sinh k ^ 2) -
      (Ξ.2 + Ξ.1) * (Real.sinh (2 * k) + 2 * k) / (8 * k * Real.cosh k ^ 2) =
      (Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) * (Ξ.2 + Ξ.1) /
        (2 * k * Real.sinh (2 * k) ^ 2) := by
    rw [Real.sinh_two_mul k, Real.cosh_two_mul k]
    field_simp [hk.ne', hshk, hchk]; simp [hid2]; ring
  have hrad_nn : 0 ≤ (Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
      Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) * (Ξ.2 - Ξ.1) ^ 2 := by
    have : 0 ≤ Real.sinh (2 * k) ^ 2 - 4 * k ^ 2 := by
      nlinarith [sinh_gt_of_pos (by linarith : 0 < 2 * k)]
    positivity
  rw [had_add, had_sub, show ((Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) * (Ξ.2 + Ξ.1) /
        (2 * k * Real.sinh (2 * k) ^ 2)) ^ 2 +
      4 * ((Ξ.2 - Ξ.1) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) /
        (16 * k ^ 2 * Real.sinh (2 * k) ^ 2)) =
      ((Real.sinh (2 * k) - 2 * k * Real.cosh (2 * k)) ^ 2 * (Ξ.2 + Ξ.1) ^ 2 +
        Real.sinh (2 * k) ^ 2 * (Real.sinh (2 * k) ^ 2 - 4 * k ^ 2) * (Ξ.2 - Ξ.1) ^ 2) /
        (2 * k * Real.sinh (2 * k) ^ 2) ^ 2 by field_simp [hk.ne', hsh2k]; ring,
    Real.sqrt_div hrad_nn, Real.sqrt_sq (by positivity)]; ring
private lemma muCritK_quad_identity {k : ℝ} (Ξ : ℝ × ℝ) {u₁ u₂ : H2ZeroSlab}
    (hd1_eq : u₁.deriv (-1) = u₁.deriv 1) (hd2_eq : u₂.deriv (-1) = -u₂.deriv 1)
    (he1_pos : 0 < h2Energy k u₁) (he2_pos : 0 < h2Energy k u₂) (c₁ c₂ : ℝ) :
    let y₁ := c₁ * Real.sqrt (h2Energy k u₁); let y₂ := c₂ * Real.sqrt (h2Energy k u₂)
    Ξ.1 * ((c₁ • u₁ + c₂ • u₂).deriv (-1)) ^ 2 + Ξ.2 * ((c₁ • u₁ + c₂ • u₂).deriv 1) ^ 2 =
      ((Ξ.2 + Ξ.1) * (u₁.deriv 1) ^ 2 / h2Energy k u₁) * y₁ ^ 2 +
      2 * ((Ξ.2 - Ξ.1) * (u₁.deriv 1 * u₂.deriv 1) /
        Real.sqrt (h2Energy k u₁ * h2Energy k u₂)) * y₁ * y₂ +
      ((Ξ.2 + Ξ.1) * (u₂.deriv 1) ^ 2 / h2Energy k u₂) * y₂ ^ 2 := by
  dsimp only
  rw [H2ZeroSlab.deriv_add, H2ZeroSlab.deriv_smul, H2ZeroSlab.deriv_smul,
    H2ZeroSlab.deriv_add, H2ZeroSlab.deriv_smul, H2ZeroSlab.deriv_smul,
    hd1_eq, hd2_eq, Real.sqrt_mul he1_pos.le]
  have hsq1 := Real.sq_sqrt he1_pos.le; have hsq2 := Real.sq_sqrt he2_pos.le
  field_simp [he1_pos.ne', he2_pos.ne', (Real.sqrt_pos.mpr he1_pos).ne',
    (Real.sqrt_pos.mpr he2_pos).ne']; rw [hsq1, hsq2]; ring

/-- Sharp upper bound for the boundary Navier-slip quadratic form in terms of the $H^2_k$ energy
on $\tilde{H}^2((-1, 1))$ when $\xi_- \ge 0 \lor \xi_+ \ge 0$. -/
theorem boundary_quadratic_le_muCritK_mul_energy {k : ℝ} {Ξ : ℝ × ℝ}
    (hk : 0 < k) (hΞ : 0 ≤ Ξ.1 ∨ 0 ≤ Ξ.2) (u : H2ZeroSlab) :
    Ξ.1 * (u.deriv (-1)) ^ 2 + Ξ.2 * (u.deriv 1) ^ 2 ≤
      muCritK k Ξ * ∫ x in (-1 : ℝ)..1,
        ((u.deriv2Lp : ℝ → ℝ) x ^ 2 + 2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2) := by
  rcases exists_ortho_basis hk with
    ⟨u₁, u₂, hd1, hd1_eq, hd1_pos, hinner1, he1, hd2, hd2_eq, hd2_pos, hinner2, he2⟩
  have he1_pos : 0 < h2Energy k u₁ := by rw [he1]; positivity
  have he2_pos : 0 < h2Energy k u₂ := by rw [he2]; positivity
  set c₁ := (u.deriv 1 + u.deriv (-1)) / (2 * u₁.deriv 1)
  set c₂ := (u.deriv 1 - u.deriv (-1)) / (2 * u₂.deriv 1)
  set w := c₁ • u₁ + c₂ • u₂; set ψ := u - w
  have hw1 : w.deriv 1 = u.deriv 1 := by
    rw [H2ZeroSlab.deriv_add, H2ZeroSlab.deriv_smul, H2ZeroSlab.deriv_smul]
    dsimp [c₁, c₂]; field_simp [hd1_pos.ne', hd2_pos.ne']; ring
  have hwm1 : w.deriv (-1) = u.deriv (-1) := by
    rw [H2ZeroSlab.deriv_add, H2ZeroSlab.deriv_smul, H2ZeroSlab.deriv_smul, hd1_eq, hd2_eq]
    dsimp [c₁, c₂]; field_simp [hd1_pos.ne', hd2_pos.ne']; ring
  have hψm1 : ψ.deriv (-1) = 0 := by rw [H2ZeroSlab.deriv_sub, hwm1, sub_self]
  have hψ1 : ψ.deriv 1 = 0 := by rw [H2ZeroSlab.deriv_sub, hw1, sub_self]
  have henergy : h2Energy k u = h2Energy k ψ + c₁ ^ 2 * h2Energy k u₁ + c₂ ^ 2 * h2Energy k u₂ := by
    conv_lhs => rw [← sub_add_cancel u w]
    exact h2Energy_linComb ψ u₁ u₂ (by rw [hinner2, hd1_eq]; ring)
      (by rw [hinner1, hψ1, hψm1]; ring) (by rw [hinner2, hψ1, hψm1]; ring) c₁ c₂
  set y₁ := c₁ * Real.sqrt (h2Energy k u₁); set y₂ := c₂ * Real.sqrt (h2Energy k u₂)
  have hy_sq : y₁ ^ 2 + y₂ ^ 2 = c₁ ^ 2 * h2Energy k u₁ + c₂ ^ 2 * h2Energy k u₂ := by
    dsimp [y₁, y₂]; rw [mul_pow, mul_pow, Real.sq_sqrt he1_pos.le, Real.sq_sqrt he2_pos.le]
  have heig_eq := muCritK_eq_eigMax2 hk Ξ hd1 hd1_pos he1 hd2 hd2_pos he2
  have hE_nn : 0 ≤ muCritK k Ξ := muCritK_nonneg hk hΞ
  change Ξ.1 * (u.deriv (-1)) ^ 2 + Ξ.2 * (u.deriv 1) ^ 2 ≤ muCritK k Ξ * h2Energy k u
  rw [← hwm1, ← hw1, muCritK_quad_identity Ξ hd1_eq hd2_eq he1_pos he2_pos c₁ c₂,
    heig_eq, henergy]
  refine (quadForm2_le_eigMax2 _ _ _ y₁ y₂).trans ?_
  rw [hy_sq, ← heig_eq]; exact mul_le_mul_of_nonneg_left (by linarith [h2Energy_nonneg k ψ]) hE_nn
/-- Attainment of equality in `boundary_quadratic_le_muCritK_mul_energy` on a nonzero element of
$\tilde{H}^2((-1, 1))$. -/
theorem exists_extremal_muCritK {k : ℝ} (hk : 0 < k) (Ξ : ℝ × ℝ) :
    ∃ u : H2ZeroSlab, u ≠ 0 ∧
      Ξ.1 * (u.deriv (-1)) ^ 2 + Ξ.2 * (u.deriv 1) ^ 2 =
        muCritK k Ξ * ∫ x in (-1 : ℝ)..1,
          ((u.deriv2Lp : ℝ → ℝ) x ^ 2 + 2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2) := by
  rcases exists_ortho_basis hk with
    ⟨u₁, u₂, hd1, hd1_eq, hd1_pos, hinner1, he1, hd2, hd2_eq, hd2_pos, hinner2, he2⟩
  have he1_pos : 0 < h2Energy k u₁ := by rw [he1]; positivity
  have he2_pos : 0 < h2Energy k u₂ := by rw [he2]; positivity
  rcases exists_quadForm2_eq_eigMax2 ((Ξ.2 + Ξ.1) * (u₁.deriv 1) ^ 2 / h2Energy k u₁)
    ((Ξ.2 - Ξ.1) * (u₁.deriv 1 * u₂.deriv 1) / Real.sqrt (h2Energy k u₁ * h2Energy k u₂))
    ((Ξ.2 + Ξ.1) * (u₂.deriv 1) ^ 2 / h2Energy k u₂) with ⟨y₁, y₂, hy_ne, heig⟩
  let c₁ := y₁ / Real.sqrt (h2Energy k u₁); let c₂ := y₂ / Real.sqrt (h2Energy k u₂)
  let u := c₁ • u₁ + c₂ • u₂
  have he0 : h2Energy k 0 = 0 := by
    rw [h2Energy, H2ZeroSlab.deriv2Lp_zero, intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact integral_eq_zero_of_ae (by
      filter_upwards [Lp.coeFn_zero ℝ 2 slabMeasure1D] with x hx; rw [hx]; simp)
  have henergy_u : h2Energy k u = y₁ ^ 2 + y₂ ^ 2 := by
    have hlin := h2Energy_linComb 0 u₁ u₂ (by rw [hinner2, hd1_eq]; ring)
      (by rw [hinner1, H2ZeroSlab.deriv_zero 1, H2ZeroSlab.deriv_zero (-1)]; ring)
      (by rw [hinner2, H2ZeroSlab.deriv_zero 1, H2ZeroSlab.deriv_zero (-1)]; ring) c₁ c₂
    rw [zero_add, he0] at hlin; rw [hlin]; dsimp [c₁, c₂]
    rw [div_pow, div_pow, Real.sq_sqrt he1_pos.le, Real.sq_sqrt he2_pos.le]
    field_simp [he1_pos.ne', he2_pos.ne']; ring
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have hy0 : y₁ ^ 2 + y₂ ^ 2 = 0 := by rw [← henergy_u, hu0, he0]
    rcases hy_ne with h | h <;> exact h (by nlinarith [sq_nonneg y₁, sq_nonneg y₂])
  refine ⟨u, hu_ne, ?_⟩
  change Ξ.1 * (u.deriv (-1)) ^ 2 + Ξ.2 * (u.deriv 1) ^ 2 = muCritK k Ξ * h2Energy k u
  rw [henergy_u, muCritK_quad_identity Ξ hd1_eq hd2_eq he1_pos he2_pos c₁ c₂,
    muCritK_eq_eigMax2 hk Ξ hd1 hd1_pos he1 hd2 hd2_pos he2, ← heig,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr he1_pos).ne',
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr he2_pos).ne']
/-- Variational supremum representation of $\mu_c(k, \Xi)$ over nonzero elements of
$\tilde{H}^2((-1, 1))$ when $\xi_- \ge 0 \lor \xi_+ \ge 0$. -/
theorem muCritK_eq_sSup {k : ℝ} {Ξ : ℝ × ℝ} (hk : 0 < k) (hΞ : 0 ≤ Ξ.1 ∨ 0 ≤ Ξ.2) :
    muCritK k Ξ = sSup {r : ℝ | ∃ u : H2ZeroSlab, u ≠ 0 ∧
      r = (Ξ.1 * (u.deriv (-1)) ^ 2 + Ξ.2 * (u.deriv 1) ^ 2) /
        ∫ x in (-1 : ℝ)..1,
          ((u.deriv2Lp : ℝ → ℝ) x ^ 2 + 2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2)} :=
  eq_sSup_of_le_and_exists (h2Energy_pos_of_ne k)
    (boundary_quadratic_le_muCritK_mul_energy hk hΞ) (exists_extremal_muCritK hk Ξ)
/-! ### Zero-wavenumber variational characterization -/
private lemma integral_quad_Icc (a b c : ℝ) :
    ∫ t in (-1 : ℝ)..1, (a + b * t + c * t ^ 2) = 2 * a + 2 / 3 * c := by
  have hd : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ a * t + b / 2 * t ^ 2 + c / 3 * t ^ 3)
      (a + b * x + c * x ^ 2) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    convert (((hasDerivAt_id x).const_mul a).add (h2.const_mul (b / 2))).add
      (h3.const_mul (c / 3)) using 1 <;> [rfl; ring]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]; ring
private lemma muCrit_eq_eigMax2 (Ξ : ℝ × ℝ) :
    muCrit Ξ = eigMax2 ((Ξ.2 + Ξ.1) / 6) ((Ξ.2 - Ξ.1) / (2 * Real.sqrt 3)) ((Ξ.2 + Ξ.1) / 2) := by
  dsimp [muCrit, eigMax2]
  have hsq3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  rw [show ((Ξ.2 + Ξ.1) / 6 - (Ξ.2 + Ξ.1) / 2) ^ 2 + 4 * ((Ξ.2 - Ξ.1) / (2 * Real.sqrt 3)) ^ 2 =
      (2 / 3 : ℝ) ^ 2 * (Ξ.2 ^ 2 - Ξ.2 * Ξ.1 + Ξ.1 ^ 2) by field_simp [hs3_ne]; nlinarith [hsq3],
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
private lemma muCrit_quad_identity (Ξ : ℝ × ℝ) (p q : ℝ) :
    Ξ.1 * ((p - q) / 2) ^ 2 + Ξ.2 * ((p + q) / 2) ^ 2 =
      ((Ξ.2 + Ξ.1) / 6) * (Real.sqrt (3 / 2) * p) ^ 2 +
      2 * ((Ξ.2 - Ξ.1) / (2 * Real.sqrt 3)) * (Real.sqrt (3 / 2) * p) * (Real.sqrt (1 / 2) * q) +
      ((Ξ.2 + Ξ.1) / 2) * (Real.sqrt (1 / 2) * q) ^ 2 := by
  have hsq3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hprod : Real.sqrt (3 / 2) * Real.sqrt (1 / 2) * Real.sqrt 3 = 3 / 2 := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num),
      show (3 / 2 : ℝ) * (1 / 2) * 3 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmid : 2 * ((Ξ.2 - Ξ.1) / (2 * Real.sqrt 3)) * (Real.sqrt (3 / 2) * p) *
      (Real.sqrt (1 / 2) * q) = ((Ξ.2 - Ξ.1) / 2) * p * q := by
    calc _ = ((Ξ.2 - Ξ.1) * p * q * (Real.sqrt (3 / 2) * Real.sqrt (1 / 2) * Real.sqrt 3)) /
          (Real.sqrt 3 ^ 2) := by field_simp [hs3_ne]
      _ = ((Ξ.2 - Ξ.1) / 2) * p * q := by rw [hprod, hsq3]; ring
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), hmid]; ring

/-- Zero-wavenumber sharp boundary-trace inequality on $\tilde{H}^2((-1, 1))$ when
$\xi_- \ge 0 \lor \xi_+ \ge 0$. -/
theorem boundary_quadratic_le_muCrit_mul_energy {Ξ : ℝ × ℝ}
    (hΞ : 0 ≤ Ξ.1 ∨ 0 ≤ Ξ.2) (u : H2ZeroSlab) :
    Ξ.1 * (u.deriv (-1)) ^ 2 + Ξ.2 * (u.deriv 1) ^ 2 ≤
      muCrit Ξ * ∫ x in (-1 : ℝ)..1, ((u.deriv2Lp : ℝ → ℝ) x ^ 2) := by
  set α := (u.deriv 1 - u.deriv (-1)) / 2; set β := 3 * (u.deriv 1 + u.deriv (-1)) / 2
  have hg_ii := intervalIntegrable_deriv2_full u; have hg2_ii := intervalIntegrable_deriv2_sq u
  have hpoly_ii : IntervalIntegrable (fun t : ℝ ↦ α ^ 2 + 2 * α * β * t + β ^ 2 * t ^ 2)
      volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  have hproj : 2 * α ^ 2 + 2 / 3 * β ^ 2 ≤ ∫ t in (-1 : ℝ)..1, (u.deriv2Lp : ℝ → ℝ) t ^ 2 := by
    have hnn : 0 ≤ ∫ t in (-1 : ℝ)..1, ((u.deriv2Lp : ℝ → ℝ) t - α - β * t) ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) (by norm_num) fun _ _ ↦ sq_nonneg _
    rw [intervalIntegral.integral_congr (fun t _ ↦
          show ((u.deriv2Lp : ℝ → ℝ) t - α - β * t) ^ 2 =
            (((u.deriv2Lp : ℝ → ℝ) t ^ 2 - (2 * α) * (u.deriv2Lp : ℝ → ℝ) t) -
              (2 * β) * (id t * (u.deriv2Lp : ℝ → ℝ) t)) +
              (α ^ 2 + 2 * α * β * t + β ^ 2 * t ^ 2) by simp only [id_eq]; ring),
        intervalIntegral.integral_add ((hg2_ii.sub (hg_ii.const_mul _)).sub
          ((hg_ii.continuousOn_mul continuousOn_id).const_mul _)) hpoly_ii,
        intervalIntegral.integral_sub (hg2_ii.sub (hg_ii.const_mul _))
          ((hg_ii.continuousOn_mul continuousOn_id).const_mul _),
        intervalIntegral.integral_sub hg2_ii (hg_ii.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_quad_Icc,
        u.integral_deriv2_eq_deriv_sub (s := -1) (x := 1) (by norm_num) (by norm_num)] at hnn
    simp only [id_eq] at hnn; rw [integral_mul_deriv2_eq_deriv_add u] at hnn
    dsimp [α, β] at hnn ⊢; linarith
  set y₁ := Real.sqrt (3 / 2) * (u.deriv 1 + u.deriv (-1))
  set y₂ := Real.sqrt (1 / 2) * (u.deriv 1 - u.deriv (-1))
  have hy_sq : y₁ ^ 2 + y₂ ^ 2 = 2 * α ^ 2 + 2 / 3 * β ^ 2 := by
    dsimp [y₁, y₂, α, β]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; ring
  have hnum : Ξ.1 * (u.deriv (-1)) ^ 2 + Ξ.2 * (u.deriv 1) ^ 2 =
      ((Ξ.2 + Ξ.1) / 6) * y₁ ^ 2 + 2 * ((Ξ.2 - Ξ.1) / (2 * Real.sqrt 3)) * y₁ * y₂ +
        ((Ξ.2 + Ξ.1) / 2) * y₂ ^ 2 := by
    have hq := muCrit_quad_identity Ξ (u.deriv 1 + u.deriv (-1)) (u.deriv 1 - u.deriv (-1))
    rwa [show ((u.deriv 1 + u.deriv (-1) - (u.deriv 1 - u.deriv (-1))) / 2) = u.deriv (-1) by ring,
      show ((u.deriv 1 + u.deriv (-1) + (u.deriv 1 - u.deriv (-1))) / 2) = u.deriv 1 by ring] at hq
  have hmu_nonneg : 0 ≤ muCrit Ξ := muCrit_nonneg hΞ
  rw [hnum, muCrit_eq_eigMax2 Ξ]
  refine (quadForm2_le_eigMax2 _ _ _ y₁ y₂).trans ?_
  rw [hy_sq, ← muCrit_eq_eigMax2 Ξ]; exact mul_le_mul_of_nonneg_left hproj hmu_nonneg

/-- Attainment of equality in `boundary_quadratic_le_muCrit_mul_energy` on a nonzero element of
$\tilde{H}^2((-1, 1))$. -/
theorem exists_extremal_muCrit (Ξ : ℝ × ℝ) :
    ∃ u : H2ZeroSlab, u ≠ 0 ∧
      Ξ.1 * (u.deriv (-1)) ^ 2 + Ξ.2 * (u.deriv 1) ^ 2 =
        muCrit Ξ * ∫ x in (-1 : ℝ)..1, ((u.deriv2Lp : ℝ → ℝ) x ^ 2) := by
  rcases exists_quadForm2_eq_eigMax2 ((Ξ.2 + Ξ.1) / 6) ((Ξ.2 - Ξ.1) / (2 * Real.sqrt 3))
    ((Ξ.2 + Ξ.1) / 2) with ⟨y₁, y₂, hy_ne, heig⟩
  let p := y₁ / Real.sqrt (3 / 2); let q := y₂ / Real.sqrt (1 / 2)
  let α := q / 2; let β := 3 * p / 2
  let w : ℝ → ℝ := fun x ↦ α / 2 * (x ^ 2 - 1) + β / 6 * (x ^ 3 - x)
  let w1 : ℝ → ℝ := fun x ↦ α * x + β / 2 * x ^ 2 - β / 6; let w2 : ℝ → ℝ := fun x ↦ α + β * x
  have hd1 : ∀ x, HasDerivAt w (w1 x) x := fun x ↦ by
    have h2 := by simpa using hasDerivAt_pow 2 x
    have h3 := by simpa using hasDerivAt_pow 3 x
    convert ((h2.sub (hasDerivAt_const x 1)).const_mul (α / 2)).add
      ((h3.sub (hasDerivAt_id x)).const_mul (β / 6)) using 1 <;> [rfl; (dsimp [w1]; ring)]
  have hd2 : ∀ x, HasDerivAt w1 (w2 x) x := fun x ↦ by
    have h2 := by simpa using hasDerivAt_pow 2 x
    convert (((hasDerivAt_id x).const_mul α).add (h2.const_mul (β / 2))).sub
      (hasDerivAt_const x (β / 6)) using 1 <;> [rfl; (dsimp [w2]; ring)]
  have hm1 : w (-1) = 0 := by dsimp [w]; ring
  have h1 : w 1 = 0 := by dsimp [w]; ring
  let u := H2ZeroSlab.ofContDiff2 (by dsimp [w]; fun_prop : ContDiff ℝ 2 w) hm1 h1
  have hdu1 : u.deriv 1 = (p + q) / 2 := by
    rw [H2ZeroSlab.deriv_ofContDiff2 _ hm1 h1 (by norm_num), (hd1 1).deriv]; dsimp [w1, α, β]; ring
  have hdum1 : u.deriv (-1) = (p - q) / 2 := by
    rw [H2ZeroSlab.deriv_ofContDiff2 _ hm1 h1 (by norm_num), (hd1 (-1)).deriv]
    dsimp [w1, α, β]; ring
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have h1 : u.deriv 1 = 0 := by rw [hu0, H2ZeroSlab.deriv_zero]
    have hm1 : u.deriv (-1) = 0 := by rw [hu0, H2ZeroSlab.deriv_zero]
    have hp0 : p = 0 := by linear_combination h1 + hm1 - hdu1 - hdum1
    have hq0 : q = 0 := by linear_combination h1 - hm1 - hdu1 + hdum1
    rcases hy_ne with h | h
    · exact h ((div_eq_zero_iff.mp hp0).resolve_right (Real.sqrt_pos.mpr (by norm_num)).ne')
    · exact h ((div_eq_zero_iff.mp hq0).resolve_right (Real.sqrt_pos.mpr (by norm_num)).ne')
  refine ⟨u, hu_ne, ?_⟩
  have hq_sq : q ^ 2 = 2 * y₂ ^ 2 := by
    dsimp [q]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
  have hp_sq : p ^ 2 = 2 / 3 * y₁ ^ 2 := by
    dsimp [p]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]; ring
  have henergy : ∫ x in (-1 : ℝ)..1, ((u.deriv2Lp : ℝ → ℝ) x ^ 2) = y₁ ^ 2 + y₂ ^ 2 := by
    have hae := ofContDiff2_deriv2_ae (by dsimp [w]; fun_prop : ContDiff ℝ 2 w) hm1 h1 hd1 hd2
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx]),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      show (fun x : ℝ ↦ w2 x ^ 2) = fun t ↦ α ^ 2 + 2 * α * β * t + β ^ 2 * t ^ 2 by
        ext t; dsimp [w2]; ring, integral_quad_Icc]
    dsimp [α, β]; nlinarith [hq_sq, hp_sq]
  rw [hdu1, hdum1, henergy, muCrit_eq_eigMax2 Ξ, ← heig, muCrit_quad_identity Ξ p q,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)).ne',
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne']

/-- Variational supremum representation of $\mu_c(\Xi)$ over nonzero elements of
$\tilde{H}^2((-1, 1))$ when $\xi_- \ge 0 \lor \xi_+ \ge 0$. -/
theorem muCrit_eq_sSup {Ξ : ℝ × ℝ} (hΞ : 0 ≤ Ξ.1 ∨ 0 ≤ Ξ.2) :
    muCrit Ξ = sSup {r : ℝ | ∃ u : H2ZeroSlab, u ≠ 0 ∧
      r = (Ξ.1 * (u.deriv (-1)) ^ 2 + Ξ.2 * (u.deriv 1) ^ 2) /
        ∫ x in (-1 : ℝ)..1, ((u.deriv2Lp : ℝ → ℝ) x ^ 2)} :=
  eq_sSup_of_le_and_exists integral_deriv2_sq_pos (boundary_quadratic_le_muCrit_mul_energy hΞ)
    (exists_extremal_muCrit Ξ)
end Papers.arxiv_2512_23946
