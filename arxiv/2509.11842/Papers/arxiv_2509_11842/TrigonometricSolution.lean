module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdal Catak, Mustafa Mullahasanoglu, "More
   solutions to the decoration transformation", arXiv:2509.11842 (v1),
   https://arxiv.org/abs/2509.11842v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.TrigonometricBetaIntegral
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2509_11842.DecorationDefs

/-!
# Trigonometric Solution to the Decoration Transformation

Formalizes Section 2.2 ("Trigonometric solution") of *More solutions to the decoration
transformation* (`arXiv:2509.11842v1`), deriving the integrable trigonometric lattice spin model
solution to the decoration transformation from the
$S^2 \times S^1$ trigonometric beta integral (`QCalculus.trigonometricBetaIntegral_s2s1`).

## Main declarations

* `Papers.arxiv_2509_11842.trigPair`, `Papers.arxiv_2509_11842.trigBoltzmann`:
  four-factor infinite $q$-Pochhammer Boltzmann weight (`\label{integrableB3}`, Eq. (11)), with
  `_def`, `@[simp, grind =] _apply`, and outer-spin symmetry `trigBoltzmann_symm` proved under
  standard Lean axioms.
* `Papers.arxiv_2509_11842.trigParamsA`, `Papers.arxiv_2509_11842.trigParamsU`:
  fugacity and magnetic-flux specialization (Eqs. (12)--(13)), with `_def`, component `@[simp]`
  lemmas, product `trigParamsA_prod`, and sum `trigParamsU_sum`.
* `Papers.arxiv_2509_11842.trigSelfInteraction`, `Papers.arxiv_2509_11842.trigFactor`,
  `Papers.arxiv_2509_11842.trigContour`, `Papers.arxiv_2509_11842.trigComp`:
  self-interaction $S(\sigma_0)$ and spin-independent factor $\mathcal{R}(\alpha, \beta)$
  (`\label{self3}`, Eq. (14)) plus Eq. (10) contour integral and spectral composition rule;
  `trigFactor_eq_qPochhammer` matches the explicit $q$-Pochhammer expression of Eq. (14) under
  standard Lean axioms.
* `Papers.arxiv_2509_11842.trig_integrand_eq`, `Papers.arxiv_2509_11842.trig_rhs_eq`:
  exact integrand and right-hand side identifications with `QCalculus.trigonometricBetaIntegrand`
  and `QCalculus.trigonometricBetaRHS`, proved under standard Lean axioms.
* `Papers.arxiv_2509_11842.trig_decorationSolution`,
  `Papers.arxiv_2509_11842.trig_decorationSolution_unitCircle`:
  reduction of `QCalculus.trigonometricBetaIntegral_s2s1` to `IsDecorationSolution` (depending on
  `QCalculus.trigonometricBetaIntegral_s2s1`).
* `Papers.arxiv_2509_11842.trig_decorationSolution_witness`,
  `Papers.arxiv_2509_11842.trig_decorationSolution_witness_solution`:
  concrete joint satisfiability witness ($q = 1/4$, $\alpha_1 = \alpha_2 = 5/4$,
  $\beta_1 = \beta_2 = 0$, $x_1 = x_2 = 1$, $m_1 = 1$, $m_2 = -1$) proving all hypotheses and
  nonvanishing of `trigBoltzmann` and `trigFactor` jointly under standard Lean axioms, and
  deriving `IsDecorationSolution`.

## Source correspondence and notation remarks

* `main.tex` (`arXiv:2509.11842v1`), Section 2.2:
  - Eq. (`\label{s2s1int}`, Eq. (10)): `trigContour`, `trig_integrand_eq`, `trig_rhs_eq`.
  - Eq. (`\label{integrableB3}`, Eq. (11)): `trigPair`, `trigBoltzmann`.
    Note: `main.tex` Eq. (11) writes $W_{\alpha, \beta}$ as shorthand for $W_{\alpha_i, \beta_i}$
    (with $(v_i, v_0)$ matching the discrete spin notation $(m_i, m_0)$ used elsewhere in the
    paper).
  - Eqs. (12)--(13) (lines 190–197): `trigParamsA`, `trigParamsU`.
    Note: `main.tex` Eq. (13) line 194 has the typographical error `\alpha_2{-1}` for
    `\alpha_2^{-1}`.
  - Eq. (`\label{self3}`, Eq. (14)): `trigSelfInteraction`, `trigFactor`,
    `trigFactor_eq_qPochhammer`.
    Note: `main.tex` Eq. (14) writes $\mathcal{R}(\alpha, \beta)$ as shorthand for
    $\mathcal{R}((\alpha_1, \beta_1), (\alpha_2, \beta_2))$.

## Formalization Notes

None (the omitted caret `\alpha_2{-1}` in Eq. (13) on line 194 and the suppressed parameter
subscripts $W_{\alpha, \beta}$ in Eq. (11) / $\mathcal{R}(\alpha, \beta)$ in Eq. (14) are
benign typographical/notational shorthands noted above).
-/

public section

namespace Papers.arxiv_2509_11842

/-! ### Private Algebraic Helpers -/

private lemma cpow_half_two_mul (q : ℂ) (n : ℤ) : (q ^ (1 / 2 : ℂ)) ^ (2 * n) = q ^ n := by
  have h : (1 / 2 : ℂ) * ((2 * n : ℤ) : ℂ) = (n : ℂ) := by push_cast; ring
  rw [← Complex.cpow_mul_int, h, Complex.cpow_intCast]

private lemma q_mul_cpow_half_neg_two_mul {q : ℂ} (hq : q ≠ 0) (b : ℤ) :
    q * (q ^ (1 / 2 : ℂ)) ^ (-2 * b) = q ^ (1 - b) := by
  rw [show (-2 * b : ℤ) = 2 * (-b) by ring, cpow_half_two_mul, ← zpow_one_add₀ hq,
    sub_eq_add_neg]

private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ j : Fin 4, P j := by
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma inv_zpow_neg_two (a : ℂ) : (a ^ (-2 : ℤ))⁻¹ = a ^ 2 := by
  rw [zpow_neg, inv_inv, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]

private lemma trigPair_mul_inv_eq (q r a z : ℂ) (u₁ u₂ : ℤ) :
    (TauCeti.qPochhammerInf (q * r ^ u₁ / (a * z)) q /
        TauCeti.qPochhammerInf (r ^ u₁ * (a * z)) q) *
      (TauCeti.qPochhammerInf (q * r ^ u₂ / (a * z⁻¹)) q /
        TauCeti.qPochhammerInf (r ^ u₂ * (a * z⁻¹)) q) =
      (TauCeti.qPochhammerInf (q * r ^ u₁ / (a * z)) q *
        TauCeti.qPochhammerInf (q * r ^ u₂ * z / a) q) /
      (TauCeti.qPochhammerInf (r ^ u₁ * a * z) q *
        TauCeti.qPochhammerInf (r ^ u₂ * a / z) q) := by
  have h1 : q * r ^ u₂ / (a * z⁻¹) = q * r ^ u₂ * z / a := by
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have h2 : r ^ u₁ * (a * z) = r ^ u₁ * a * z := by ring
  have h3 : r ^ u₂ * (a * z⁻¹) = r ^ u₂ * a / z := by
    simp [div_eq_mul_inv, mul_assoc]
  rw [h1, h2, h3, div_mul_div_comm]

private lemma prod_Ioi_fin_four (f : Fin 4 → Fin 4 → ℂ) :
    (∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, f j k) =
      f 0 1 * f 0 2 * f 0 3 * f 1 2 * f 1 3 * f 2 3 := by
  rw [Fin.prod_univ_four]
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [h0, h1, h2, h3]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  rw [Finset.prod_singleton, Finset.prod_empty, mul_one]
  ring

private lemma qPochhammerInf_ne_zero_of_one_lt_of_div_four_lt_one {a : ℝ}
    (ha₁ : 1 < a) (ha₄ : a / 4 < 1) :
    TauCeti.qPochhammerInf (a : ℂ) (1 / 4 : ℂ) ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero (by norm_num) fun k h ↦ ?_
  cases k with
  | zero =>
    simp only [pow_zero, mul_one] at h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    linarith
  | succ k =>
    have hnorm : ‖(a : ℂ) * (1 / 4 : ℂ) ^ (k + 1)‖ < 1 := by
      have ha0 : 0 ≤ a := by linarith
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0,
        show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
      have hpow : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by positivity) (by norm_num))
      nlinarith
    rw [h] at hnorm
    norm_num at hnorm

/-! ### Boltzmann Weight, Fugacities, Self-Interaction, and Contour -/

section Definitions

/-- Single sign-combination factor
$(q^{1 + u / 2} a^{-1}; q)_\infty / (q^{u / 2} a; q)_\infty$ appearing in the trigonometric
Boltzmann weight and normalization factor. -/
noncomputable def trigPair (q a : ℂ) (u : ℤ) : ℂ :=
  TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ u / a) q /
    TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ u * a) q

/-- Defining equality for `Papers.arxiv_2509_11842.trigPair`. -/
theorem trigPair_def (q a : ℂ) (u : ℤ) :
    trigPair q a u =
      TauCeti.qPochhammerInf (q * (q ^ (1 / 2 : ℂ)) ^ u / a) q /
        TauCeti.qPochhammerInf ((q ^ (1 / 2 : ℂ)) ^ u * a) q := by
  rw [trigPair]

/-- The Boltzmann weight `W_{(α, β)}(σ₁, σ₂)` of the integrable trigonometric lattice spin model,
given as the product over the four sign choices `(ε₁, ε₂) ∈ {±1} × {±1}` of
`trigPair q (p.1⁻¹ * σ₁.1 ^ ε₁ * σ₂.1 ^ ε₂) (-p.2 + ε₁ * σ₁.2 + ε₂ * σ₂.2)`. -/
noncomputable def trigBoltzmann (q : ℂ) (p : ℂ × ℤ) (σ₁ σ₂ : ℂ × ℤ) : ℂ :=
  trigPair q (p.1⁻¹ * σ₁.1 * σ₂.1) (-p.2 + σ₁.2 + σ₂.2) *
    trigPair q (p.1⁻¹ * σ₁.1 * σ₂.1⁻¹) (-p.2 + σ₁.2 - σ₂.2) *
    trigPair q (p.1⁻¹ * σ₁.1⁻¹ * σ₂.1) (-p.2 - σ₁.2 + σ₂.2) *
    trigPair q (p.1⁻¹ * σ₁.1⁻¹ * σ₂.1⁻¹) (-p.2 - σ₁.2 - σ₂.2)

/-- Unapplied defining equality for `Papers.arxiv_2509_11842.trigBoltzmann`. -/
theorem trigBoltzmann_def (q : ℂ) (p : ℂ × ℤ) :
    trigBoltzmann q p = fun σ₁ σ₂ ↦
      trigPair q (p.1⁻¹ * σ₁.1 * σ₂.1) (-p.2 + σ₁.2 + σ₂.2) *
        trigPair q (p.1⁻¹ * σ₁.1 * σ₂.1⁻¹) (-p.2 + σ₁.2 - σ₂.2) *
        trigPair q (p.1⁻¹ * σ₁.1⁻¹ * σ₂.1) (-p.2 - σ₁.2 + σ₂.2) *
        trigPair q (p.1⁻¹ * σ₁.1⁻¹ * σ₂.1⁻¹) (-p.2 - σ₁.2 - σ₂.2) := by
  ext σ₁ σ₂
  rw [trigBoltzmann]

/-- Pointwise evaluation formula for `Papers.arxiv_2509_11842.trigBoltzmann`. -/
@[simp, grind =]
theorem trigBoltzmann_apply (q : ℂ) (p σ₁ σ₂ : ℂ × ℤ) :
    trigBoltzmann q p σ₁ σ₂ =
      trigPair q (p.1⁻¹ * σ₁.1 * σ₂.1) (-p.2 + σ₁.2 + σ₂.2) *
        trigPair q (p.1⁻¹ * σ₁.1 * σ₂.1⁻¹) (-p.2 + σ₁.2 - σ₂.2) *
        trigPair q (p.1⁻¹ * σ₁.1⁻¹ * σ₂.1) (-p.2 - σ₁.2 + σ₂.2) *
        trigPair q (p.1⁻¹ * σ₁.1⁻¹ * σ₂.1⁻¹) (-p.2 - σ₁.2 - σ₂.2) := by
  rw [trigBoltzmann]

/-- Spin symmetry of the trigonometric Boltzmann weight under swapping `σ₁ ↔ σ₂`. -/
theorem trigBoltzmann_symm (q : ℂ) (p σ₁ σ₂ : ℂ × ℤ) :
    trigBoltzmann q p σ₁ σ₂ = trigBoltzmann q p σ₂ σ₁ := by
  simp only [trigBoltzmann_apply]
  have h1 : p.1⁻¹ * σ₁.1 * σ₂.1 = p.1⁻¹ * σ₂.1 * σ₁.1 := by ring
  have h2 : p.1⁻¹ * σ₁.1 * σ₂.1⁻¹ = p.1⁻¹ * σ₂.1⁻¹ * σ₁.1 := by ring
  have h3 : p.1⁻¹ * σ₁.1⁻¹ * σ₂.1 = p.1⁻¹ * σ₂.1 * σ₁.1⁻¹ := by ring
  have h4 : p.1⁻¹ * σ₁.1⁻¹ * σ₂.1⁻¹ = p.1⁻¹ * σ₂.1⁻¹ * σ₁.1⁻¹ := by ring
  have u1 : -p.2 + σ₁.2 + σ₂.2 = -p.2 + σ₂.2 + σ₁.2 := by ring
  have u2 : -p.2 + σ₁.2 - σ₂.2 = -p.2 - σ₂.2 + σ₁.2 := by ring
  have u3 : -p.2 - σ₁.2 + σ₂.2 = -p.2 + σ₂.2 - σ₁.2 := by ring
  have u4 : -p.2 - σ₁.2 - σ₂.2 = -p.2 - σ₂.2 - σ₁.2 := by ring
  rw [h1, h2, h3, h4, u1, u2, u3, u4]
  ring

/-- Continuous fugacity parameters `a : Fin 4 → ℂ` specialized as
`(x₁ * α₁⁻¹, x₁⁻¹ * α₁⁻¹, x₂ * α₂⁻¹, x₂⁻¹ * α₂⁻¹)`. -/
noncomputable def trigParamsA (α₁ α₂ x₁ x₂ : ℂ) : Fin 4 → ℂ :=
  ![x₁ * α₁⁻¹, x₁⁻¹ * α₁⁻¹, x₂ * α₂⁻¹, x₂⁻¹ * α₂⁻¹]

/-- Unapplied defining equality for `Papers.arxiv_2509_11842.trigParamsA`. -/
theorem trigParamsA_def (α₁ α₂ x₁ x₂ : ℂ) :
    trigParamsA α₁ α₂ x₁ x₂ = ![x₁ * α₁⁻¹, x₁⁻¹ * α₁⁻¹, x₂ * α₂⁻¹, x₂⁻¹ * α₂⁻¹] := by
  rw [trigParamsA]

/-- Zeroth component of `Papers.arxiv_2509_11842.trigParamsA`. -/
@[simp]
theorem trigParamsA_zero (α₁ α₂ x₁ x₂ : ℂ) : trigParamsA α₁ α₂ x₁ x₂ 0 = x₁ * α₁⁻¹ := by
  rw [trigParamsA]; rfl

/-- First component of `Papers.arxiv_2509_11842.trigParamsA`. -/
@[simp]
theorem trigParamsA_one (α₁ α₂ x₁ x₂ : ℂ) : trigParamsA α₁ α₂ x₁ x₂ 1 = x₁⁻¹ * α₁⁻¹ := by
  rw [trigParamsA]; rfl

/-- Second component of `Papers.arxiv_2509_11842.trigParamsA`. -/
@[simp]
theorem trigParamsA_two (α₁ α₂ x₁ x₂ : ℂ) : trigParamsA α₁ α₂ x₁ x₂ 2 = x₂ * α₂⁻¹ := by
  rw [trigParamsA]; rfl

/-- Third component of `Papers.arxiv_2509_11842.trigParamsA`. -/
@[simp]
theorem trigParamsA_three (α₁ α₂ x₁ x₂ : ℂ) : trigParamsA α₁ α₂ x₁ x₂ 3 = x₂⁻¹ * α₂⁻¹ := by
  rw [trigParamsA]; rfl

/-- Product of all four specialized fugacity parameters (`∏ j, a j = α₁⁻² α₂⁻²`). -/
theorem trigParamsA_prod {α₁ α₂ x₁ x₂ : ℂ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    (∏ j : Fin 4, trigParamsA α₁ α₂ x₁ x₂ j) = α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ) := by
  rw [Fin.prod_univ_four]
  simp only [trigParamsA_zero, trigParamsA_one, trigParamsA_two, trigParamsA_three]
  calc
    x₁ * α₁⁻¹ * (x₁⁻¹ * α₁⁻¹) * (x₂ * α₂⁻¹) * (x₂⁻¹ * α₂⁻¹)
        = (x₁ * x₁⁻¹) * (x₂ * x₂⁻¹) * ((α₁ ^ 2)⁻¹ * (α₂ ^ 2)⁻¹) := by ring
    _ = 1 * 1 * ((α₁ ^ 2)⁻¹ * (α₂ ^ 2)⁻¹) := by
        rw [mul_inv_cancel₀ hx₁, mul_inv_cancel₀ hx₂]
    _ = α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ) := by
        rw [one_mul, one_mul, zpow_neg, zpow_neg]
        norm_cast

/-- Discrete magnetic-flux parameters `u : Fin 4 → ℤ` specialized as
`(m₁ - β₁, -m₁ - β₁, m₂ - β₂, -m₂ - β₂)`. -/
def trigParamsU (β₁ β₂ m₁ m₂ : ℤ) : Fin 4 → ℤ :=
  ![m₁ - β₁, -m₁ - β₁, m₂ - β₂, -m₂ - β₂]

/-- Unapplied defining equality for `Papers.arxiv_2509_11842.trigParamsU`. -/
theorem trigParamsU_def (β₁ β₂ m₁ m₂ : ℤ) :
    trigParamsU β₁ β₂ m₁ m₂ = ![m₁ - β₁, -m₁ - β₁, m₂ - β₂, -m₂ - β₂] := by
  rw [trigParamsU]

/-- Zeroth component of `Papers.arxiv_2509_11842.trigParamsU`. -/
@[simp]
theorem trigParamsU_zero (β₁ β₂ m₁ m₂ : ℤ) : trigParamsU β₁ β₂ m₁ m₂ 0 = m₁ - β₁ := by
  rw [trigParamsU]; rfl

/-- First component of `Papers.arxiv_2509_11842.trigParamsU`. -/
@[simp]
theorem trigParamsU_one (β₁ β₂ m₁ m₂ : ℤ) : trigParamsU β₁ β₂ m₁ m₂ 1 = -m₁ - β₁ := by
  rw [trigParamsU]; rfl

/-- Second component of `Papers.arxiv_2509_11842.trigParamsU`. -/
@[simp]
theorem trigParamsU_two (β₁ β₂ m₁ m₂ : ℤ) : trigParamsU β₁ β₂ m₁ m₂ 2 = m₂ - β₂ := by
  rw [trigParamsU]; rfl

/-- Third component of `Papers.arxiv_2509_11842.trigParamsU`. -/
@[simp]
theorem trigParamsU_three (β₁ β₂ m₁ m₂ : ℤ) : trigParamsU β₁ β₂ m₁ m₂ 3 = -m₂ - β₂ := by
  rw [trigParamsU]; rfl

/-- Sum of all four specialized magnetic-flux parameters (`∑ i, u i = -2 * (β₁ + β₂)`). -/
theorem trigParamsU_sum (β₁ β₂ m₁ m₂ : ℤ) :
    (∑ i : Fin 4, trigParamsU β₁ β₂ m₁ m₂ i) = -2 * (β₁ + β₂) := by
  rw [Fin.sum_univ_four]
  simp only [trigParamsU_zero, trigParamsU_one, trigParamsU_two, trigParamsU_three]
  ring

/-- The central-spin self-interaction `S(σ₀)` coming from the
$SU(2)$ vector multiplet contribution on $S^2 \times S^1$. -/
noncomputable def trigSelfInteraction (q : ℂ) (σ₀ : ℂ × ℤ) : ℂ :=
  (1 - q ^ σ₀.2 * σ₀.1 ^ 2) * (1 - q ^ σ₀.2 * σ₀.1 ^ (-2 : ℤ)) / (q ^ σ₀.2 * σ₀.1 ^ (4 * σ₀.2))

/-- Unapplied defining equality for `Papers.arxiv_2509_11842.trigSelfInteraction`. -/
theorem trigSelfInteraction_def (q : ℂ) :
    trigSelfInteraction q = fun σ₀ ↦
      (1 - q ^ σ₀.2 * σ₀.1 ^ 2) * (1 - q ^ σ₀.2 * σ₀.1 ^ (-2 : ℤ)) /
        (q ^ σ₀.2 * σ₀.1 ^ (4 * σ₀.2)) := by
  ext σ₀
  rw [trigSelfInteraction]

/-- Pointwise evaluation formula for `Papers.arxiv_2509_11842.trigSelfInteraction`. -/
@[simp, grind =]
theorem trigSelfInteraction_apply (q : ℂ) (σ₀ : ℂ × ℤ) :
    trigSelfInteraction q σ₀ =
      (1 - q ^ σ₀.2 * σ₀.1 ^ 2) * (1 - q ^ σ₀.2 * σ₀.1 ^ (-2 : ℤ)) /
        (q ^ σ₀.2 * σ₀.1 ^ (4 * σ₀.2)) := by
  rw [trigSelfInteraction]

/-- The spin-independent prefactor `R(p₁, p₂)`. -/
noncomputable def trigFactor (q : ℂ) (p₁ p₂ : ℂ × ℤ) : ℂ :=
  (trigPair q (p₁.1 ^ (-2 : ℤ)) (-2 * p₁.2) * trigPair q (p₂.1 ^ (-2 : ℤ)) (-2 * p₂.2)) /
    trigPair q ((p₁.1 * p₂.1) ^ (-2 : ℤ)) (-2 * (p₁.2 + p₂.2))

/-- Defining equality for `Papers.arxiv_2509_11842.trigFactor`. -/
theorem trigFactor_def (q : ℂ) (p₁ p₂ : ℂ × ℤ) :
    trigFactor q p₁ p₂ =
      (trigPair q (p₁.1 ^ (-2 : ℤ)) (-2 * p₁.2) * trigPair q (p₂.1 ^ (-2 : ℤ)) (-2 * p₂.2)) /
        trigPair q ((p₁.1 * p₂.1) ^ (-2 : ℤ)) (-2 * (p₁.2 + p₂.2)) := by
  rw [trigFactor]

/-- Explicit $q$-Pochhammer form of `trigFactor` matching `\label{self3}`. -/
theorem trigFactor_eq_qPochhammer {q : ℂ} (hq₀ : q ≠ 0) (p₁ p₂ : ℂ × ℤ) :
    trigFactor q p₁ p₂ =
      ((TauCeti.qPochhammerInf (q ^ (1 - p₁.2) * p₁.1 ^ 2) q /
          TauCeti.qPochhammerInf (q ^ (-p₁.2) * p₁.1 ^ (-2 : ℤ)) q) *
        (TauCeti.qPochhammerInf (q ^ (1 - p₂.2) * p₂.1 ^ 2) q /
          TauCeti.qPochhammerInf (q ^ (-p₂.2) * p₂.1 ^ (-2 : ℤ)) q)) /
      (TauCeti.qPochhammerInf (q ^ (1 - p₁.2 - p₂.2) * (p₁.1 ^ 2 * p₂.1 ^ 2)) q /
        TauCeti.qPochhammerInf
          (q ^ (-p₁.2 - p₂.2) * (p₁.1 ^ (-2 : ℤ) * p₂.1 ^ (-2 : ℤ))) q) := by
  rw [trigFactor_def, trigPair_def, trigPair_def, trigPair_def]
  have hnum (a : ℂ) (b : ℤ) :
      q * (q ^ (1 / 2 : ℂ)) ^ (-2 * b) / a ^ (-2 : ℤ) = q ^ (1 - b) * a ^ 2 := by
    rw [div_eq_mul_inv, inv_zpow_neg_two, q_mul_cpow_half_neg_two_mul hq₀]
  have hden (a : ℂ) (b : ℤ) :
      (q ^ (1 / 2 : ℂ)) ^ (-2 * b) * a ^ (-2 : ℤ) = q ^ (-b) * a ^ (-2 : ℤ) := by
    rw [show (-2 * b : ℤ) = 2 * (-b) by ring, cpow_half_two_mul]
  rw [hnum p₁.1 p₁.2, hden p₁.1 p₁.2, hnum p₂.1 p₂.2, hden p₂.1 p₂.2,
    hnum (p₁.1 * p₂.1) (p₁.2 + p₂.2), hden (p₁.1 * p₂.1) (p₁.2 + p₂.2)]
  rw [mul_pow, mul_zpow]
  have he1 : 1 - (p₁.2 + p₂.2) = 1 - p₁.2 - p₂.2 := by ring
  have he2 : -(p₁.2 + p₂.2) = -p₁.2 - p₂.2 := by ring
  rw [he1, he2]

/-- Symmetry of `Papers.arxiv_2509_11842.trigFactor` in its two spectral parameters. -/
theorem trigFactor_comm (q : ℂ) (p₁ p₂ : ℂ × ℤ) : trigFactor q p₁ p₂ = trigFactor q p₂ p₁ := by
  simp only [trigFactor_def, mul_comm, add_comm]

/-- The $S^2 \times S^1$ unit-circle contour integral functional
$f \mapsto \frac{1}{4 \pi i} \oint_{|z|=1} \frac{f(z)}{z}\,dz$. -/
noncomputable def trigContour (f : ℂ → ℂ) : ℂ :=
  (4 * Real.pi * Complex.I)⁻¹ * circleIntegral (fun z ↦ z⁻¹ * f z) 0 1

/-- Defining equality for `Papers.arxiv_2509_11842.trigContour`. -/
theorem trigContour_def (f : ℂ → ℂ) :
    trigContour f = (4 * Real.pi * Complex.I)⁻¹ * circleIntegral (fun z ↦ z⁻¹ * f z) 0 1 := by
  rw [trigContour]

/-- Spectral parameter composition on `ℂ × ℤ`: multiplicative on continuous spectral
parameters `α₁ * α₂` and additive on discrete spectral parameters `β₁ + β₂`. -/
def trigComp (p₁ p₂ : ℂ × ℤ) : ℂ × ℤ :=
  (p₁.1 * p₂.1, p₁.2 + p₂.2)

/-- Defining equality for `Papers.arxiv_2509_11842.trigComp`. -/
theorem trigComp_def (p₁ p₂ : ℂ × ℤ) : trigComp p₁ p₂ = (p₁.1 * p₂.1, p₁.2 + p₂.2) := by
  rw [trigComp]

/-- First projection of `Papers.arxiv_2509_11842.trigComp`. -/
@[simp]
theorem trigComp_fst (p₁ p₂ : ℂ × ℤ) : (trigComp p₁ p₂).1 = p₁.1 * p₂.1 := by
  rw [trigComp]

/-- Second projection of `Papers.arxiv_2509_11842.trigComp`. -/
@[simp]
theorem trigComp_snd (p₁ p₂ : ℂ × ℤ) : (trigComp p₁ p₂).2 = p₁.2 + p₂.2 := by
  rw [trigComp]

/-- Commutativity of `Papers.arxiv_2509_11842.trigComp`. -/
theorem trigComp_comm (p₁ p₂ : ℂ × ℤ) : trigComp p₁ p₂ = trigComp p₂ p₁ := by
  simp only [trigComp_def, mul_comm, add_comm]

end Definitions

/-! ### Reduction of the Trigonometric Beta Integral to the Decoration Transformation -/

section Reduction

/-- Exact pointwise identification of the trigonometric decoration integrand with
`QCalculus.trigonometricBetaIntegrand` under `trigParamsA` and `trigParamsU`. -/
theorem trig_integrand_eq (q x₁ x₂ α₁ α₂ z : ℂ) (m₁ m₂ y β₁ β₂ : ℤ) :
    trigSelfInteraction q (z, y) * trigBoltzmann q (α₁, β₁) (x₁, m₁) (z, y) *
        trigBoltzmann q (α₂, β₂) (x₂, m₂) (z, y) =
      QCalculus.trigonometricBetaIntegrand q (trigParamsA α₁ α₂ x₁ x₂)
        (trigParamsU β₁ β₂ m₁ m₂) y z := by
  rw [trigSelfInteraction_apply, trigBoltzmann_apply, trigBoltzmann_apply,
    QCalculus.trigonometricBetaIntegrand_apply, Fin.prod_univ_four]
  simp only [trigParamsA_zero, trigParamsA_one, trigParamsA_two, trigParamsA_three,
    trigParamsU_zero, trigParamsU_one, trigParamsU_two, trigParamsU_three, trigPair_def]
  rw [show α₁⁻¹ * x₁ = x₁ * α₁⁻¹ by ring, show α₁⁻¹ * x₁⁻¹ = x₁⁻¹ * α₁⁻¹ by ring,
    show α₂⁻¹ * x₂ = x₂ * α₂⁻¹ by ring, show α₂⁻¹ * x₂⁻¹ = x₂⁻¹ * α₂⁻¹ by ring,
    show -β₁ + m₁ + y = m₁ - β₁ + y by ring, show -β₁ + m₁ - y = m₁ - β₁ - y by ring,
    show -β₁ - m₁ + y = -m₁ - β₁ + y by ring, show -β₁ - m₁ - y = -m₁ - β₁ - y by ring,
    show -β₂ + m₂ + y = m₂ - β₂ + y by ring, show -β₂ + m₂ - y = m₂ - β₂ - y by ring,
    show -β₂ - m₂ + y = -m₂ - β₂ + y by ring, show -β₂ - m₂ - y = -m₂ - β₂ - y by ring]
  have hassoc : ∀ (S a1 a2 a3 a4 b1 b2 b3 b4 : ℂ),
      S * (a1 * a2 * a3 * a4) * (b1 * b2 * b3 * b4) =
        S * ((a1 * a2) * (a3 * a4) * ((b1 * b2) * (b3 * b4))) := fun _ _ _ _ _ _ _ _ _ ↦ by
    ring
  rw [hassoc]
  have hj0 := trigPair_mul_inv_eq q (q ^ (1 / 2 : ℂ)) (x₁ * α₁⁻¹) z (m₁ - β₁ + y) (m₁ - β₁ - y)
  have hj1 := trigPair_mul_inv_eq q (q ^ (1 / 2 : ℂ)) (x₁⁻¹ * α₁⁻¹) z (-m₁ - β₁ + y)
    (-m₁ - β₁ - y)
  have hj2 := trigPair_mul_inv_eq q (q ^ (1 / 2 : ℂ)) (x₂ * α₂⁻¹) z (m₂ - β₂ + y) (m₂ - β₂ - y)
  have hj3 := trigPair_mul_inv_eq q (q ^ (1 / 2 : ℂ)) (x₂⁻¹ * α₂⁻¹) z (-m₂ - β₂ + y)
    (-m₂ - β₂ - y)
  rw [hj0, hj1, hj2, hj3]
  ring

/-- Exact algebraic identification of `QCalculus.trigonometricBetaRHS` under `trigParamsA` and
`trigParamsU` with `trigFactor q (α₁, β₁) (α₂, β₂) *`
`trigBoltzmann q (trigComp (α₁, β₁) (α₂, β₂)) (x₁, m₁) (x₂, m₂)`. -/
theorem trig_rhs_eq {q α₁ α₂ x₁ x₂ : ℂ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (β₁ β₂ m₁ m₂ : ℤ) :
    QCalculus.trigonometricBetaRHS q (trigParamsA α₁ α₂ x₁ x₂)
        (trigParamsU β₁ β₂ m₁ m₂) =
      trigFactor q (α₁, β₁) (α₂, β₂) *
        trigBoltzmann q (trigComp (α₁, β₁) (α₂, β₂)) (x₁, m₁) (x₂, m₂) := by
  rw [QCalculus.trigonometricBetaRHS_def, trigParamsA_prod hx₁ hx₂, trigParamsU_sum,
    prod_Ioi_fin_four]
  simp only [trigParamsA_zero, trigParamsA_one, trigParamsA_two, trigParamsA_three,
    trigParamsU_zero, trigParamsU_one, trigParamsU_two, trigParamsU_three]
  have hsum :
      TauCeti.qPochhammerInf
          ((q ^ (1 / 2 : ℂ)) ^ (-2 * (β₁ + β₂)) * (α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ))) q /
        TauCeti.qPochhammerInf
          (q * (q ^ (1 / 2 : ℂ)) ^ (-2 * (β₁ + β₂)) / (α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ))) q =
      (trigPair q ((α₁ * α₂) ^ (-2 : ℤ)) (-2 * (β₁ + β₂)))⁻¹ := by
    rw [trigPair_def, inv_div, mul_zpow]
  have h01 : (x₁ * α₁⁻¹) * (x₁⁻¹ * α₁⁻¹) = α₁ ^ (-2 : ℤ) := by
    rw [show (x₁ * α₁⁻¹) * (x₁⁻¹ * α₁⁻¹) = (x₁ * x₁⁻¹) * (α₁ ^ 2)⁻¹ by ring,
      mul_inv_cancel₀ hx₁, one_mul, zpow_neg]
    norm_cast
  have h23 : (x₂ * α₂⁻¹) * (x₂⁻¹ * α₂⁻¹) = α₂ ^ (-2 : ℤ) := by
    rw [show (x₂ * α₂⁻¹) * (x₂⁻¹ * α₂⁻¹) = (x₂ * x₂⁻¹) * (α₂ ^ 2)⁻¹ by ring,
      mul_inv_cancel₀ hx₂, one_mul, zpow_neg]
    norm_cast
  have hu01 : (m₁ - β₁) + (-m₁ - β₁) = -2 * β₁ := by ring
  have hu23 : (m₂ - β₂) + (-m₂ - β₂) = -2 * β₂ := by ring
  have h02 : (x₁ * α₁⁻¹) * (x₂ * α₂⁻¹) = (α₁ * α₂)⁻¹ * x₁ * x₂ := by simp; ring
  have h03 : (x₁ * α₁⁻¹) * (x₂⁻¹ * α₂⁻¹) = (α₁ * α₂)⁻¹ * x₁ * x₂⁻¹ := by simp; ring
  have h12 : (x₁⁻¹ * α₁⁻¹) * (x₂ * α₂⁻¹) = (α₁ * α₂)⁻¹ * x₁⁻¹ * x₂ := by simp; ring
  have h13 : (x₁⁻¹ * α₁⁻¹) * (x₂⁻¹ * α₂⁻¹) = (α₁ * α₂)⁻¹ * x₁⁻¹ * x₂⁻¹ := by simp; ring
  have hu02 : (m₁ - β₁) + (m₂ - β₂) = -(β₁ + β₂) + m₁ + m₂ := by ring
  have hu03 : (m₁ - β₁) + (-m₂ - β₂) = -(β₁ + β₂) + m₁ - m₂ := by ring
  have hu12 : (-m₁ - β₁) + (m₂ - β₂) = -(β₁ + β₂) - m₁ + m₂ := by ring
  have hu13 : (-m₁ - β₁) + (-m₂ - β₂) = -(β₁ + β₂) - m₁ - m₂ := by ring
  rw [hsum, h01, h23, hu01, hu23, h02, h03, h12, h13, hu02, hu03, hu12, hu13]
  rw [trigFactor_def, trigBoltzmann_apply]
  simp only [trigComp_fst, trigComp_snd, trigPair_def, div_eq_mul_inv]
  ring

/-- The trigonometric lattice spin model satisfies the decoration transformation under the
$S^2 \times S^1$ convergence and nonvanishing conditions of
`QCalculus.trigonometricBetaIntegral_s2s1`. -/
theorem trig_decorationSolution {q α₁ α₂ x₁ x₂ : ℂ} {β₁ β₂ m₁ m₂ : ℤ}
    (hq₀ : q ≠ 0) (hq₁ : ‖q‖ < 1) (hx₁₀ : x₁ ≠ 0) (hx₂₀ : x₂ ≠ 0)
    (hα₁₀ : α₁ ≠ 0) (hα₂₀ : α₂ ≠ 0)
    (ha₁p : ‖x₁ * α₁⁻¹‖ < 1) (ha₁m : ‖x₁⁻¹ * α₁⁻¹‖ < 1)
    (ha₂p : ‖x₂ * α₂⁻¹‖ < 1) (ha₂m : ‖x₂⁻¹ * α₂⁻¹‖ < 1)
    (hbal : ‖q‖ < ‖α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ)‖)
    (hden_sum : TauCeti.qPochhammerInf
      (q * (q ^ (1 / 2 : ℂ)) ^ (-2 * (β₁ + β₂)) / (α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ))) q ≠ 0)
    (hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf
        ((q ^ (1 / 2 : ℂ)) ^ (trigParamsU β₁ β₂ m₁ m₂ j + trigParamsU β₁ β₂ m₁ m₂ k) *
          (trigParamsA α₁ α₂ x₁ x₂ j * trigParamsA α₁ α₂ x₁ x₂ k)) q ≠ 0) :
    IsDecorationSolution trigContour trigComp (trigBoltzmann q) (trigSelfInteraction q)
      (trigFactor q) (α₁, β₁) (α₂, β₂) (x₁, m₁) (x₂, m₂) := by
  let a := trigParamsA α₁ α₂ x₁ x₂
  let u := trigParamsU β₁ β₂ m₁ m₂
  have ha_norm : ∀ j : Fin 4, ‖a j‖ < 1 := by
    intro j
    fin_cases j <;> assumption
  have ha_ne : ∀ j : Fin 4, a j ≠ 0 := by
    intro j
    fin_cases j <;> simp [a, hx₁₀, hx₂₀, hα₁₀, hα₂₀]
  have hbal' : ‖q‖ < ‖∏ j : Fin 4, a j‖ := by
    simpa [a, trigParamsA_prod hx₁₀ hx₂₀] using hbal
  have hden_sum' : TauCeti.qPochhammerInf
      (q * (q ^ (1 / 2 : ℂ)) ^ (∑ i : Fin 4, u i) / ∏ i : Fin 4, a i) q ≠ 0 := by
    simpa [a, u, trigParamsU_sum, trigParamsA_prod hx₁₀ hx₂₀] using hden_sum
  have hint := QCalculus.trigonometricBetaIntegral_s2s1 hq₀ hq₁ ha_norm ha_ne hbal' hden_sum'
    hden_pair
  refine isDecorationSolution_of_integrand_eq
    (F := fun y z ↦ QCalculus.trigonometricBetaIntegrand q a u y z)
    (rhs := QCalculus.trigonometricBetaRHS q a u) ?_ ?_ (trig_rhs_eq hx₁₀ hx₂₀ β₁ β₂ m₁ m₂)
  · intro m₀ x₀
    exact trig_integrand_eq q x₁ x₂ α₁ α₂ x₀ m₁ m₂ m₀ β₁ β₂
  · simpa only [trigContour_def, ← QCalculus.trigonometricBetaTerm_def] using hint

/-- Unit-circle specialization of `Papers.arxiv_2509_11842.trig_decorationSolution`:
when both outer continuous spins lie on the unit circle (`‖x₁‖ = 1`, `‖x₂‖ = 1`) and the
continuous spectral parameters satisfy `1 < ‖α₁‖`, `1 < ‖α₂‖`, nonvanishing and all four
norm bounds `‖xᵢ^{±1} αᵢ⁻¹‖ < 1` hold automatically. -/
theorem trig_decorationSolution_unitCircle {q α₁ α₂ x₁ x₂ : ℂ} {β₁ β₂ m₁ m₂ : ℤ}
    (hq₀ : q ≠ 0) (hq₁ : ‖q‖ < 1)
    (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1) (hα₁ : 1 < ‖α₁‖) (hα₂ : 1 < ‖α₂‖)
    (hbal : ‖q‖ < ‖α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ)‖)
    (hden_sum : TauCeti.qPochhammerInf
      (q * (q ^ (1 / 2 : ℂ)) ^ (-2 * (β₁ + β₂)) / (α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ))) q ≠ 0)
    (hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf
        ((q ^ (1 / 2 : ℂ)) ^ (trigParamsU β₁ β₂ m₁ m₂ j + trigParamsU β₁ β₂ m₁ m₂ k) *
          (trigParamsA α₁ α₂ x₁ x₂ j * trigParamsA α₁ α₂ x₁ x₂ k)) q ≠ 0) :
    IsDecorationSolution trigContour trigComp (trigBoltzmann q) (trigSelfInteraction q)
      (trigFactor q) (α₁, β₁) (α₂, β₂) (x₁, m₁) (x₂, m₂) := by
  have hx₁₀ : x₁ ≠ 0 := by intro h; simp [h] at hx₁
  have hx₂₀ : x₂ ≠ 0 := by intro h; simp [h] at hx₂
  have hα₁₀ : α₁ ≠ 0 := by intro h; simp [h] at hα₁; norm_num at hα₁
  have hα₂₀ : α₂ ≠ 0 := by intro h; simp [h] at hα₂; norm_num at hα₂
  have ha₁p : ‖x₁ * α₁⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, hx₁, one_mul]
    exact inv_lt_one_of_one_lt₀ hα₁
  have ha₁m : ‖x₁⁻¹ * α₁⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, norm_inv, hx₁, inv_one, one_mul]
    exact inv_lt_one_of_one_lt₀ hα₁
  have ha₂p : ‖x₂ * α₂⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, hx₂, one_mul]
    exact inv_lt_one_of_one_lt₀ hα₂
  have ha₂m : ‖x₂⁻¹ * α₂⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, norm_inv, hx₂, inv_one, one_mul]
    exact inv_lt_one_of_one_lt₀ hα₂
  exact trig_decorationSolution hq₀ hq₁ hx₁₀ hx₂₀ hα₁₀ hα₂₀ ha₁p ha₁m ha₂p ha₂m
    hbal hden_sum hden_pair

end Reduction

/-! ### Concrete Joint Non-Vacuity Witness (Standard Lean Axioms) -/

section Witness

/-- Concrete joint non-vacuity witness for the trigonometric decoration transformation at
`q = 1 / 4`, `α₁ = 5 / 4`, `α₂ = 5 / 4`, `β₁ = 0`, `β₂ = 0`, `x₁ = 1`, `x₂ = 1`, `m₁ = 1`,
`m₂ = -1`. Proved entirely under standard Lean axioms, verifying all hypotheses of
`trig_decorationSolution` / `trig_decorationSolution_unitCircle` together with nonvanishing of
`trigFactor` and `trigBoltzmann`. -/
theorem trig_decorationSolution_witness :
    let q : ℂ := 1 / 4
    let α₁ : ℂ := 5 / 4
    let α₂ : ℂ := 5 / 4
    let β₁ : ℤ := 0
    let β₂ : ℤ := 0
    let x₁ : ℂ := 1
    let x₂ : ℂ := 1
    let m₁ : ℤ := 1
    let m₂ : ℤ := -1
    q ≠ 0 ∧ ‖q‖ < 1 ∧ ‖x₁‖ = 1 ∧ ‖x₂‖ = 1 ∧ 1 < ‖α₁‖ ∧ 1 < ‖α₂‖ ∧
      ‖q‖ < ‖α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ)‖ ∧
      TauCeti.qPochhammerInf
        (q * (q ^ (1 / 2 : ℂ)) ^ (-2 * (β₁ + β₂)) / (α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ))) q ≠ 0 ∧
      (∀ j k : Fin 4, j < k →
        TauCeti.qPochhammerInf
          ((q ^ (1 / 2 : ℂ)) ^ (trigParamsU β₁ β₂ m₁ m₂ j + trigParamsU β₁ β₂ m₁ m₂ k) *
            (trigParamsA α₁ α₂ x₁ x₂ j * trigParamsA α₁ α₂ x₁ x₂ k)) q ≠ 0) ∧
      trigFactor q (α₁, β₁) (α₂, β₂) ≠ 0 ∧
      trigBoltzmann q (α₁, β₁) (x₁, m₁) (x₂, m₂) ≠ 0 ∧
      trigBoltzmann q (trigComp (α₁, β₁) (α₂, β₂)) (x₁, m₁) (x₂, m₂) ≠ 0 := by
  intro q α₁ α₂ β₁ β₂ x₁ x₂ m₁ m₂
  have hq₀ : q ≠ 0 := by norm_num [q]
  have hq₁ : ‖q‖ < 1 := by norm_num [q]
  have hx₁ : ‖x₁‖ = 1 := by norm_num [x₁]
  have hx₂ : ‖x₂‖ = 1 := by norm_num [x₂]
  have hα₁ : 1 < ‖α₁‖ := by norm_num [α₁]
  have hα₂ : 1 < ‖α₂‖ := by norm_num [α₂]
  have hαsq : (5 / 4 : ℂ) ^ (-2 : ℤ) = 16 / 25 := by norm_num
  have hbal : ‖q‖ < ‖α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ)‖ := by
    change ‖q‖ < ‖(5 / 4 : ℂ) ^ (-2 : ℤ) * (5 / 4 : ℂ) ^ (-2 : ℤ)‖
    rw [hαsq]
    norm_num [q]
  have hden_sum : TauCeti.qPochhammerInf
      (q * (q ^ (1 / 2 : ℂ)) ^ (-2 * (β₁ + β₂)) / (α₁ ^ (-2 : ℤ) * α₂ ^ (-2 : ℤ))) q ≠ 0 := by
    change TauCeti.qPochhammerInf
      (q * (q ^ (1 / 2 : ℂ)) ^ (-2 * ((0 : ℤ) + 0)) /
        ((5 / 4 : ℂ) ^ (-2 : ℤ) * (5 / 4 : ℂ) ^ (-2 : ℤ))) q ≠ 0
    simp only [add_zero, mul_zero, zpow_zero, mul_one, hαsq]
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_
    norm_num [q]
  have hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf
        ((q ^ (1 / 2 : ℂ)) ^ (trigParamsU β₁ β₂ m₁ m₂ j + trigParamsU β₁ β₂ m₁ m₂ k) *
          (trigParamsA α₁ α₂ x₁ x₂ j * trigParamsA α₁ α₂ x₁ x₂ k)) q ≠ 0 := by
    refine forall_fin_four ?_ ?_ ?_ ?_ <;> refine forall_fin_four ?_ ?_ ?_ ?_
    all_goals intro hjk
    all_goals try exact absurd hjk (by decide)
    · simp only [trigParamsU_zero, trigParamsU_one, trigParamsA_zero, trigParamsA_one,
        β₁, m₁, α₁, x₁]
      norm_num
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ (by norm_num [q])
    · simp only [trigParamsU_zero, trigParamsU_two, trigParamsA_zero, trigParamsA_two,
        β₁, β₂, m₁, m₂, α₁, α₂, x₁, x₂]
      norm_num
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ (by norm_num [q])
    · simp only [trigParamsU_zero, trigParamsU_three, trigParamsA_zero, trigParamsA_three,
        β₁, β₂, m₁, m₂, α₁, α₂, x₁, x₂]
      rw [show (1 - 0 + (-(-1) - 0) : ℤ) = 2 * 1 by norm_num, cpow_half_two_mul, zpow_one]
      refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ ?_
      norm_num [q]
    · simp only [trigParamsU_one, trigParamsU_two, trigParamsA_one, trigParamsA_two,
        β₁, β₂, m₁, m₂, α₁, α₂, x₁, x₂]
      rw [show (-1 - 0 + (-1 - 0) : ℤ) = 2 * (-1) by norm_num, cpow_half_two_mul]
      have harg : q ^ (-1 : ℤ) * ((1⁻¹ * (5 / 4 : ℂ)⁻¹) * (1 * (5 / 4 : ℂ)⁻¹)) =
          ((64 / 25 : ℝ) : ℂ) := by
        norm_num [q]
      rw [harg]
      exact qPochhammerInf_ne_zero_of_one_lt_of_div_four_lt_one (by norm_num) (by norm_num)
    · simp only [trigParamsU_one, trigParamsU_three, trigParamsA_one, trigParamsA_three,
        β₁, β₂, m₁, m₂, α₁, α₂, x₁, x₂]
      norm_num
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ (by norm_num [q])
    · simp only [trigParamsU_two, trigParamsU_three, trigParamsA_two, trigParamsA_three,
        β₂, m₂, α₂, x₂]
      norm_num
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ (by norm_num [q])
  have hpair_0 : ∀ {a : ℂ}, ‖q / a‖ < 1 → ‖a‖ < 1 → trigPair q a 0 ≠ 0 := by
    intro a h1 h2
    rw [trigPair_def, zpow_zero, mul_one, one_mul]
    exact div_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ h1)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ h2)
  have hfac : trigFactor q (α₁, β₁) (α₂, β₂) ≠ 0 := by
    rw [trigFactor_def]
    simp only [β₁, β₂, mul_zero, add_zero]
    have hp1 : trigPair q (α₁ ^ (-2 : ℤ)) 0 ≠ 0 := by
      refine hpair_0 ?_ ?_ <;> norm_num [q, α₁]
    have hp2 : trigPair q (α₂ ^ (-2 : ℤ)) 0 ≠ 0 := by
      refine hpair_0 ?_ ?_ <;> norm_num [q, α₂]
    have hp12 : trigPair q ((α₁ * α₂) ^ (-2 : ℤ)) 0 ≠ 0 := by
      refine hpair_0 ?_ ?_ <;> norm_num [q, α₁, α₂]
    exact div_ne_zero (mul_ne_zero hp1 hp2) hp12
  have hw1 : trigBoltzmann q (α₁, β₁) (x₁, m₁) (x₂, m₂) ≠ 0 := by
    simp only [trigBoltzmann_apply, α₁, β₁, x₁, m₁, x₂, m₂]
    have h0 : trigPair q ((5 / 4 : ℂ)⁻¹ * 1 * 1) 0 ≠ 0 := by
      refine hpair_0 ?_ ?_ <;> norm_num [q]
    have h2 : trigPair q ((5 / 4 : ℂ)⁻¹ * 1 * 1⁻¹) (-(0 : ℤ) + 1 - (-1)) ≠ 0 := by
      rw [trigPair_def, show (-(0 : ℤ) + 1 - (-1) : ℤ) = 2 * 1 by norm_num,
        cpow_half_two_mul, zpow_one]
      exact div_ne_zero
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ (by norm_num [q]))
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ (by norm_num [q]))
    have hm2 : trigPair q ((5 / 4 : ℂ)⁻¹ * 1⁻¹ * 1) (-(0 : ℤ) - 1 + (-1)) ≠ 0 := by
      rw [trigPair_def, show (-(0 : ℤ) - 1 + (-1) : ℤ) = 2 * (-1) by norm_num,
        cpow_half_two_mul]
      have harg1 : q * q ^ (-1 : ℤ) / ((5 / 4 : ℂ)⁻¹ * 1⁻¹ * 1) = ((5 / 4 : ℝ) : ℂ) := by
        norm_num [q]
      have harg2 : q ^ (-1 : ℤ) * ((5 / 4 : ℂ)⁻¹ * 1⁻¹ * 1) = ((16 / 5 : ℝ) : ℂ) := by
        norm_num [q]
      rw [harg1, harg2]
      exact div_ne_zero
        (qPochhammerInf_ne_zero_of_one_lt_of_div_four_lt_one (by norm_num) (by norm_num))
        (qPochhammerInf_ne_zero_of_one_lt_of_div_four_lt_one (by norm_num) (by norm_num))
    have h0' : trigPair q ((5 / 4 : ℂ)⁻¹ * 1⁻¹ * 1⁻¹) (-(0 : ℤ) - 1 - (-1)) ≠ 0 := by
      simpa using h0
    have h0'' : trigPair q ((5 / 4 : ℂ)⁻¹ * 1 * 1) (-(0 : ℤ) + 1 + (-1)) ≠ 0 := by
      simpa using h0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0'' h2) hm2) h0'
  have hw12 : trigBoltzmann q (trigComp (α₁, β₁) (α₂, β₂)) (x₁, m₁) (x₂, m₂) ≠ 0 := by
    simp only [trigBoltzmann_apply, trigComp_fst, trigComp_snd, α₁, α₂, β₁, β₂, x₁, m₁, x₂, m₂]
    have h0 : trigPair q (((5 / 4 : ℂ) * (5 / 4))⁻¹ * 1 * 1) 0 ≠ 0 := by
      refine hpair_0 ?_ ?_ <;> norm_num [q]
    have h2 : trigPair q (((5 / 4 : ℂ) * (5 / 4))⁻¹ * 1 * 1⁻¹)
        (-((0 : ℤ) + 0) + 1 - (-1)) ≠ 0 := by
      rw [trigPair_def, show (-((0 : ℤ) + 0) + 1 - (-1) : ℤ) = 2 * 1 by norm_num,
        cpow_half_two_mul, zpow_one]
      exact div_ne_zero
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ (by norm_num [q]))
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq₁ (by norm_num [q]))
    have hm2 : trigPair q (((5 / 4 : ℂ) * (5 / 4))⁻¹ * 1⁻¹ * 1)
        (-((0 : ℤ) + 0) - 1 + (-1)) ≠ 0 := by
      rw [trigPair_def, show (-((0 : ℤ) + 0) - 1 + (-1) : ℤ) = 2 * (-1) by norm_num,
        cpow_half_two_mul]
      have harg1 : q * q ^ (-1 : ℤ) / (((5 / 4 : ℂ) * (5 / 4))⁻¹ * 1⁻¹ * 1) =
          ((25 / 16 : ℝ) : ℂ) := by
        norm_num [q]
      have harg2 : q ^ (-1 : ℤ) * (((5 / 4 : ℂ) * (5 / 4))⁻¹ * 1⁻¹ * 1) =
          ((64 / 25 : ℝ) : ℂ) := by
        norm_num [q]
      rw [harg1, harg2]
      exact div_ne_zero
        (qPochhammerInf_ne_zero_of_one_lt_of_div_four_lt_one (by norm_num) (by norm_num))
        (qPochhammerInf_ne_zero_of_one_lt_of_div_four_lt_one (by norm_num) (by norm_num))
    have h0' : trigPair q (((5 / 4 : ℂ) * (5 / 4))⁻¹ * 1⁻¹ * 1⁻¹)
        (-((0 : ℤ) + 0) - 1 - (-1)) ≠ 0 := by
      simpa using h0
    have h0'' : trigPair q (((5 / 4 : ℂ) * (5 / 4))⁻¹ * 1 * 1)
        (-((0 : ℤ) + 0) + 1 + (-1)) ≠ 0 := by
      simpa using h0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0'' h2) hm2) h0'
  exact ⟨hq₀, hq₁, hx₁, hx₂, hα₁, hα₂, hbal, hden_sum, hden_pair, hfac, hw1, hw12⟩

/-- Non-degenerate concrete evaluation of `trig_decorationSolution_unitCircle` at the witness
`trig_decorationSolution_witness`, deriving both `IsDecorationSolution` and nonvanishing of the
right-hand side `trigFactor * trigBoltzmann`. -/
theorem trig_decorationSolution_witness_solution :
    IsDecorationSolution trigContour trigComp (trigBoltzmann (1 / 4 : ℂ))
      (trigSelfInteraction (1 / 4 : ℂ)) (trigFactor (1 / 4 : ℂ))
      ((5 / 4 : ℂ), (0 : ℤ)) ((5 / 4 : ℂ), (0 : ℤ)) ((1 : ℂ), (1 : ℤ)) ((1 : ℂ), (-1 : ℤ)) ∧
      trigFactor (1 / 4 : ℂ) ((5 / 4 : ℂ), (0 : ℤ)) ((5 / 4 : ℂ), (0 : ℤ)) ≠ 0 ∧
      trigBoltzmann (1 / 4 : ℂ) (trigComp ((5 / 4 : ℂ), (0 : ℤ)) ((5 / 4 : ℂ), (0 : ℤ)))
        ((1 : ℂ), (1 : ℤ)) ((1 : ℂ), (-1 : ℤ)) ≠ 0 := by
  obtain ⟨hq₀, hq₁, hx₁, hx₂, hα₁, hα₂, hbal, hden_sum, hden_pair, hfac, _, hw12⟩ :=
    trig_decorationSolution_witness
  exact ⟨trig_decorationSolution_unitCircle hq₀ hq₁ hx₁ hx₂ hα₁ hα₂ hbal hden_sum hden_pair,
    hfac, hw12⟩

end Witness

end Papers.arxiv_2509_11842
