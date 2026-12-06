module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burcu Gürbüz, Aytül Gökçe, and Mahmut
   Modanlı, "A comprehensive numerical investigation of a coupled mathematical model of neuronal
   excitability", arXiv:2501.18013v1, https://arxiv.org/abs/2501.18013. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18013.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# FitzHugh–Nagumo Equilibria, Hopf Bifurcations, and Benchmark Regimes (Section 2)

Formalization of the current-dependent equilibrium theory, Hopf bifurcation locus, stability
switching, and concrete parameter regimes (`a = 0.22`, `γ = 1.18`, `μ = 0.008` with
`I ∈ {0.05, 0.2, 0.6}`) from Section 2 (Subsections 2.1–2.2, lines 256–302) of
Burcu Gürbüz, Aytül Gökçe, and Mahmut Modanlı, *A comprehensive numerical investigation of a
coupled mathematical model of neuronal excitability* (`arXiv:2501.18013v1`).

## Main declarations

- **Current-potential curve and unique equilibrium**: `Papers.arxiv_2501_18013.fhnSteadyCurrent`,
  `Papers.arxiv_2501_18013.hasDerivAt_fhnSteadyCurrent`,
  `Papers.arxiv_2501_18013.strictMono_fhnSteadyCurrent`,
  `Papers.arxiv_2501_18013.existsUnique_fhnEquilibrium_of_mul_lt_three`.
- **General-current stability and Hopf bifurcation locus**:
  `Papers.arxiv_2501_18013.fhnHopfCondition_iff`,
  `Papers.arxiv_2501_18013.fhnHopf_purelyImaginary_eigenvalues`,
  `Papers.arxiv_2501_18013.fhnEquilibrium_stable_of_trace_neg`,
  `Papers.arxiv_2501_18013.fhnEquilibrium_unstable_eigenvalues_of_trace_pos`.
- **Benchmark parameters (`a = 0.22`, `γ = 1.18`, `μ = 0.008`)**:
  `Papers.arxiv_2501_18013.benchmarkA`, `Papers.arxiv_2501_18013.benchmarkGamma`,
  `Papers.arxiv_2501_18013.benchmarkMu`, `Papers.arxiv_2501_18013.benchmarkA_def`,
  `Papers.arxiv_2501_18013.benchmarkGamma_def`, `Papers.arxiv_2501_18013.benchmarkMu_def`,
  `Papers.arxiv_2501_18013.benchmark_existsUnique_equilibrium`,
  `Papers.arxiv_2501_18013.benchmark_hopf_points`,
  `Papers.arxiv_2501_18013.benchmark_I005_stableFocus`,
  `Papers.arxiv_2501_18013.benchmark_I020_unstableNode`,
  `Papers.arxiv_2501_18013.benchmark_I060_stableNode`.

## Source correspondence

- Eq. (3) for general `I` (lines 198–206, 256–258): `fhnSteadyCurrent`,
  `strictMono_fhnSteadyCurrent`, `existsUnique_fhnEquilibrium_of_mul_lt_three`.
- Hopf bifurcation analysis (`Tr ℳ = 0`, lines 256, 273, 285–298):
  `fhnHopfCondition_iff`, `fhnHopf_purelyImaginary_eigenvalues`,
  `fhnEquilibrium_stable_of_trace_neg`, `fhnEquilibrium_unstable_eigenvalues_of_trace_pos`.
- Numerical regimes `I = 0.05, 0.2, 0.6`, `HB₁`, `HB₂` (lines 260–298):
  `benchmark_existsUnique_equilibrium`, `benchmark_hopf_points`,
  `benchmark_I005_stableFocus`, `benchmark_I020_unstableNode`, `benchmark_I060_stableNode`.
-/

public section

open Filter Matrix

namespace Papers.arxiv_2501_18013

/-! ### 1. Current-Potential Relation and Unique Equilibrium -/

section SteadyCurrent

/-- Input current `I(v) = v / γ - f(v, a)` required for `(v, v / γ)` to be an equilibrium of
`fhnField a μ γ I`. -/
@[expose, nolint defsWithUnderscore] noncomputable def fhnSteadyCurrent (a γ v : ℝ) : ℝ :=
  v / γ - fhnNonlin a v

theorem fhnSteadyCurrent_def (a γ v : ℝ) :
    fhnSteadyCurrent a γ v = v / γ - fhnNonlin a v := rfl

/-- Expanded cubic form `fhnSteadyCurrent a γ v = v ^ 3 - (1 + a) * v ^ 2 + (a + 1 / γ) * v`. -/
theorem fhnSteadyCurrent_eq_poly (a γ v : ℝ) :
    fhnSteadyCurrent a γ v = v ^ 3 - (1 + a) * v ^ 2 + (a + 1 / γ) * v := by
  rw [fhnSteadyCurrent_def, fhnNonlin_eq_poly]; ring

/-- Equilibrium equivalence in terms of `fhnSteadyCurrent`: for `μ ≠ 0` and `γ ≠ 0`,
`fhnField a μ γ I (v, ω) = 0 ↔ ω = v / γ ∧ fhnSteadyCurrent a γ v = I`. -/
theorem fhnField_eq_zero_iff_steadyCurrent {a μ γ I : ℝ} (hμ : μ ≠ 0) (hγ : γ ≠ 0)
    (p : ℝ × ℝ) :
    fhnField a μ γ I p = 0 ↔ p.2 = p.1 / γ ∧ fhnSteadyCurrent a γ p.1 = I := by
  rw [fhnField_eq_zero_iff hμ hγ, fhnSteadyCurrent_def]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Derivative of `v ↦ fhnSteadyCurrent a γ v` equals `1 / γ - f'(v, a)`. -/
theorem hasDerivAt_fhnSteadyCurrent (a γ v : ℝ) :
    HasDerivAt (fhnSteadyCurrent a γ) (1 / γ - fhnNonlinDeriv a v) v := by
  have h := (((hasDerivAt_id v).const_mul γ⁻¹).fun_sub (hasDerivAt_fhnNonlin a v))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [fhnSteadyCurrent_def, div_eq_inv_mul]; rfl
  · simp [div_eq_inv_mul]

/-- Completing the square for the derivative of `fhnSteadyCurrent`:
`1 / γ - f'(v, a) = 3 * (v - (1 + a) / 3) ^ 2 + (1 / γ - (a ^ 2 - a + 1) / 3)`. -/
theorem one_div_sub_fhnNonlinDeriv_eq (a γ v : ℝ) :
    1 / γ - fhnNonlinDeriv a v =
      3 * (v - (1 + a) / 3) ^ 2 + (1 / γ - (a ^ 2 - a + 1) / 3) := by
  rw [fhnNonlinDeriv_def]; ring

/-- When `0 < γ` and `γ * (a ^ 2 - a + 1) < 3`, the Jacobian determinant at every `(v, ω)` is
strictly positive (for `μ > 0`) and `1 / γ - f'(v, a)` has a uniform positive lower bound. -/
theorem one_div_sub_fhnNonlinDeriv_pos {a γ : ℝ} (hγ : 0 < γ)
    (hcond : γ * (a ^ 2 - a + 1) < 3) (v : ℝ) :
    1 / γ - (a ^ 2 - a + 1) / 3 ≤ 1 / γ - fhnNonlinDeriv a v ∧
      0 < 1 / γ - (a ^ 2 - a + 1) / 3 := by
  have hlow : 0 < 1 / γ - (a ^ 2 - a + 1) / 3 := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) hγ]
    linarith
  refine ⟨?_, hlow⟩
  rw [one_div_sub_fhnNonlinDeriv_eq]
  nlinarith [sq_nonneg (v - (1 + a) / 3)]

/-- Strict monotonicity of `fhnSteadyCurrent a γ` when `0 < γ` and `γ * (a ^ 2 - a + 1) < 3`. -/
theorem strictMono_fhnSteadyCurrent {a γ : ℝ} (hγ : 0 < γ)
    (hcond : γ * (a ^ 2 - a + 1) < 3) :
    StrictMono (fhnSteadyCurrent a γ) := by
  refine strictMono_of_deriv_pos (f := fhnSteadyCurrent a γ) ?_
  intro v
  rw [(hasDerivAt_fhnSteadyCurrent a γ v).deriv]
  obtain ⟨h1, h2⟩ := one_div_sub_fhnNonlinDeriv_pos hγ hcond v
  linarith

/-- Lower linear growth bound `c * (v₂ - v₁) ≤ fhnSteadyCurrent a γ v₂ - fhnSteadyCurrent a γ v₁`
for `v₁ ≤ v₂` when `0 < γ` and `γ * (a ^ 2 - a + 1) < 3`. -/
theorem mul_sub_le_fhnSteadyCurrent_sub {a γ : ℝ} (hγ : 0 < γ)
    (hcond : γ * (a ^ 2 - a + 1) < 3) {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    (1 / γ - (a ^ 2 - a + 1) / 3) * (v₂ - v₁) ≤
      fhnSteadyCurrent a γ v₂ - fhnSteadyCurrent a γ v₁ := by
  rcases eq_or_lt_of_le hv with rfl | hlt
  · simp
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (fhnSteadyCurrent a γ)
    (fun v ↦ 1 / γ - fhnNonlinDeriv a v) hlt
    (fun v _ ↦ (hasDerivAt_fhnSteadyCurrent a γ v).continuousAt.continuousWithinAt)
    (fun v _ ↦ hasDerivAt_fhnSteadyCurrent a γ v)
  have hlow := (one_div_sub_fhnNonlinDeriv_pos hγ hcond ξ).1
  rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hξ
  rw [← hξ]
  exact mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr hv)

/-- Existence and uniqueness of the equilibrium `(v_*, ω_*)` for arbitrary input current `I : ℝ`
whenever `μ ≠ 0`, `0 < γ`, and `γ * (a ^ 2 - a + 1) < 3`. -/
theorem existsUnique_fhnEquilibrium_of_mul_lt_three {a μ γ : ℝ}
    (hμ : μ ≠ 0) (hγ : 0 < γ) (hcond : γ * (a ^ 2 - a + 1) < 3) (I : ℝ) :
    ∃! p : ℝ × ℝ, fhnField a μ γ I p = 0 := by
  set c : ℝ := 1 / γ - (a ^ 2 - a + 1) / 3
  have hc : 0 < c := (one_div_sub_fhnNonlinDeriv_pos hγ hcond 0).2
  set R : ℝ := |I| / c + 1
  have hR_pos : 0 < R := by positivity
  have hcont : ContinuousOn (fhnSteadyCurrent a γ) (Set.Icc (-R) R) :=
    (continuous_iff_continuousAt.mpr
      (fun v ↦ (hasDerivAt_fhnSteadyCurrent a γ v).continuousAt)).continuousOn
  have h0 : fhnSteadyCurrent a γ 0 = 0 := by simp [fhnSteadyCurrent_eq_poly]
  have hlow : fhnSteadyCurrent a γ (-R) ≤ I := by
    have hdiff := mul_sub_le_fhnSteadyCurrent_sub hγ hcond (v₁ := -R) (v₂ := 0) (by linarith)
    change c * (0 - -R) ≤ fhnSteadyCurrent a γ 0 - fhnSteadyCurrent a γ (-R) at hdiff
    rw [h0] at hdiff
    have h1 : fhnSteadyCurrent a γ (-R) ≤ -c * R := by linarith
    have h2 : -c * R ≤ -|I| := by
      dsimp [R]
      rw [neg_mul, mul_add, mul_div_cancel₀ _ hc.ne']
      linarith
    linarith [neg_abs_le I]
  have hhigh : I ≤ fhnSteadyCurrent a γ R := by
    have hdiff := mul_sub_le_fhnSteadyCurrent_sub hγ hcond (v₁ := 0) (v₂ := R) hR_pos.le
    rw [h0, sub_zero, sub_zero] at hdiff
    have h1 : c * R ≤ fhnSteadyCurrent a γ R := hdiff
    have h2 : |I| ≤ c * R := by
      dsimp [R]
      rw [mul_add, mul_div_cancel₀ _ hc.ne']
      linarith
    linarith [le_abs_self I]
  obtain ⟨v, _, hv⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont ⟨hlow, hhigh⟩
  refine ⟨(v, v / γ), (fhnField_eq_zero_iff_steadyCurrent hμ hγ.ne' (v, v / γ)).mpr ⟨rfl, hv⟩,
    fun q hq ↦ ?_⟩
  obtain ⟨hq2, hq1⟩ := (fhnField_eq_zero_iff_steadyCurrent hμ hγ.ne' q).mp hq
  have hv_eq : q.1 = v := (strictMono_fhnSteadyCurrent hγ hcond).injective (hq1.trans hv.symm)
  ext
  · exact hv_eq
  · simp [hq2, hv_eq]

end SteadyCurrent

/-! ### 2. Hopf Bifurcation Locus and General Stability Classification -/

section HopfAndStability

/-- Characterization of Hopf bifurcation points (`Tr ℳ = 0` and `Det ℳ > 0`):
for `0 < μ` and `0 < γ`,
`(fhnJacobian a μ γ v).trace = 0 ∧ 0 < (fhnJacobian a μ γ v).det`
if and only if `3 * v ^ 2 - 2 * (1 + a) * v + (a + μ * γ) = 0 ∧ μ * γ ^ 2 < 1`. -/
theorem fhnHopfCondition_iff {a μ γ v : ℝ} (hμ : 0 < μ) :
    ((fhnJacobian a μ γ v).trace = 0 ∧ 0 < (fhnJacobian a μ γ v).det) ↔
      (3 * v ^ 2 - 2 * (1 + a) * v + (a + μ * γ) = 0 ∧ μ * γ ^ 2 < 1) := by
  rw [fhnJacobian_trace, fhnJacobian_det, fhnNonlinDeriv_def]
  constructor
  · rintro ⟨htr, hdet⟩
    have hfp : -3 * v ^ 2 + 2 * (1 + a) * v - a = μ * γ := by
      rw [sub_eq_zero, div_eq_iff hμ.ne'] at htr
      linarith
    have hdet' : 0 < 1 - γ * (-3 * v ^ 2 + 2 * (1 + a) * v - a) :=
      (div_pos_iff_of_pos_right hμ).mp hdet
    rw [hfp] at hdet'
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨hquad, hmg⟩
    have hfp : -3 * v ^ 2 + 2 * (1 + a) * v - a = μ * γ := by linarith
    refine ⟨?_, ?_⟩
    · rw [hfp]; field_simp [hμ.ne']; ring
    · rw [hfp]; exact div_pos (by nlinarith) hμ

/-- At any Hopf bifurcation point (`Tr = 0`, `Det > 0`), the Jacobian determinant equals
`(1 - μ * γ ^ 2) / μ` and the complex eigenvalues are purely imaginary
`± i * √((1 - μ * γ ^ 2) / μ)`. -/
theorem fhnHopf_purelyImaginary_eigenvalues {a μ γ v : ℝ} (hμ : 0 < μ)
    (htr : (fhnJacobian a μ γ v).trace = 0) (hdet : 0 < (fhnJacobian a μ γ v).det) :
    let ω : ℝ := Real.sqrt ((1 - μ * γ ^ 2) / μ)
    0 < ω ∧
    (fhnJacobian a μ γ v).det = (1 - μ * γ ^ 2) / μ ∧
    ∀ lam : ℂ, ((fhnJacobian a μ γ v).map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = ⟨0, ω⟩ ∨ lam = ⟨0, -ω⟩ := by
  intro ω
  have hhopf := (fhnHopfCondition_iff hμ).mp ⟨htr, hdet⟩
  have hfp : fhnNonlinDeriv a v = μ * γ := by
    rw [fhnNonlinDeriv_def]; linarith [hhopf.1]
  have hdet_eq : (fhnJacobian a μ γ v).det = (1 - μ * γ ^ 2) / μ := by
    rw [fhnJacobian_det, hfp]; ring
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (hdet_eq ▸ hdet)
  have hω_sq : ω ^ 2 = (fhnJacobian a μ γ v).det := by
    rw [hdet_eq, Real.sq_sqrt (div_nonneg (by linarith [hhopf.2]) hμ.le)]
  refine ⟨hω_pos, hdet_eq, fun lam ↦ ?_⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two, htr]
  have hfac :
      lam ^ 2 - ((0 : ℝ) : ℂ) * lam + (((fhnJacobian a μ γ v).det : ℝ) : ℂ) =
        (lam - ⟨0, ω⟩) * (lam - ⟨0, -ω⟩) := by
    have hmul : (lam - ⟨0, ω⟩) * (lam - ⟨0, -ω⟩) =
        lam ^ 2 - (⟨0, ω⟩ + ⟨0, -ω⟩) * lam + ⟨0, ω⟩ * ⟨0, -ω⟩ := by ring
    have hsum : (⟨0, ω⟩ + ⟨0, -ω⟩ : ℂ) = ((0 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    have hprod : (⟨0, ω⟩ * ⟨0, -ω⟩ : ℂ) = (((fhnJacobian a μ γ v).det : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re]
        linarith [hω_sq]
      · simp only [Complex.mul_im, Complex.ofReal_im]
        ring
    rw [hmul, hsum, hprod]
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Any equilibrium `(v, v / γ)` of `fhnField a μ γ I` with `M.trace < 0` and `0 < M.det`
is locally asymptotically stable for the nonlinear FitzHugh–Nagumo ODE. -/
theorem fhnEquilibrium_stable_of_trace_neg {a μ γ I v : ℝ}
    (heq : fhnSteadyCurrent a γ v = I) (hμ : μ ≠ 0) (hγ : γ ≠ 0)
    (htr : (fhnJacobian a μ γ v).trace < 0) (hdet : 0 < (fhnJacobian a μ γ v).det) :
    ODE.IsLocallyAsymptoticallyStable (fhnField a μ γ I) (v, v / γ) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    ((fhnField_eq_zero_iff_steadyCurrent hμ hγ (v, v / γ)).mpr ⟨rfl, heq⟩)
    (hasFDerivAt_fhnField a μ γ I (v, v / γ))
    htr hdet

/-- When `M.trace > 0` and `M.det > 0` (e.g. between the two Hopf points), every complex
eigenvalue of `fhnJacobian a μ γ v` has strictly positive real part. -/
theorem fhnEquilibrium_unstable_eigenvalues_of_trace_pos {a μ γ v : ℝ}
    (htr : 0 < (fhnJacobian a μ γ v).trace) (hdet : 0 < (fhnJacobian a μ γ v).det) :
    ∀ lam : ℂ, ((fhnJacobian a μ γ v).map Complex.ofReal).charpoly.eval lam = 0 →
      0 < lam.re := by
  set M := fhnJacobian a μ γ v
  have hneg := (ODE.forall_re_neg_of_charpoly_finTwo_iff (-M)).mpr
    ⟨by simpa [Matrix.trace_neg] using neg_neg_of_pos htr,
     by simpa [Matrix.det_neg] using hdet⟩
  intro lam hlam
  have hre := hneg (-lam) ?_
  · simpa using hre
  · rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
      ← Matrix.trace_fin_two, ← Matrix.det_fin_two]
    rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
      ← Matrix.trace_fin_two, ← Matrix.det_fin_two] at hlam
    simp only [Matrix.trace_neg, Matrix.det_neg, Fintype.card_fin]
    have hdet_eq : ((-1 : ℝ) ^ 2 * M.det : ℝ) = M.det := by norm_num
    rw [hdet_eq]
    push_cast
    linear_combination hlam

end HopfAndStability

/-! ### 3. Benchmark Parameters (`a = 0.22`, `γ = 1.18`, `μ = 0.008`) -/

section Benchmark

/-- Paper benchmark threshold parameter `a = 0.22` (line 261). -/
@[expose, nolint defsWithUnderscore] noncomputable def benchmarkA : ℝ := 22 / 100

theorem benchmarkA_def : benchmarkA = 22 / 100 := rfl

/-- Paper benchmark recovery depletion parameter `γ = 1.18` (line 261). -/
@[expose, nolint defsWithUnderscore] noncomputable def benchmarkGamma : ℝ := 118 / 100

theorem benchmarkGamma_def : benchmarkGamma = 118 / 100 := rfl

/-- Paper benchmark time-scale parameter `μ = 0.008` (line 261). -/
@[expose, nolint defsWithUnderscore] noncomputable def benchmarkMu : ℝ := 8 / 1000

theorem benchmarkMu_def : benchmarkMu = 8 / 1000 := rfl

/-- For the paper's benchmark parameters (`a = 0.22`, `γ = 1.18`, `μ = 0.008`), every input
current `I : ℝ` admits a unique equilibrium `(v_*, ω_*)`. -/
theorem benchmark_existsUnique_equilibrium (I : ℝ) :
    ∃! p : ℝ × ℝ, fhnField benchmarkA benchmarkMu benchmarkGamma I p = 0 :=
  existsUnique_fhnEquilibrium_of_mul_lt_three
    (by norm_num [benchmarkMu]) (by norm_num [benchmarkGamma])
    (by norm_num [benchmarkA, benchmarkGamma]) I

/-- Existence and tight enclosing bounds for the two Hopf bifurcation points `HB₁` (`I ∈ (0.102,
0.103)`) and `HB₂` (`I ∈ (0.496, 0.497)`) with imaginary eigenvalue magnitude `ω ∈ (11.11, 11.12)`
at `a = 0.22`, `γ = 1.18`, `μ = 0.008` (lines 273, 290–291). -/
theorem benchmark_hopf_points :
    ∃ v₁ v₂ : ℝ,
      v₁ < v₂ ∧
      fhnSteadyCurrent benchmarkA benchmarkGamma v₁ ∈ Set.Ioo (102 / 1000 : ℝ) (103 / 1000) ∧
      fhnSteadyCurrent benchmarkA benchmarkGamma v₂ ∈ Set.Ioo (496 / 1000 : ℝ) (497 / 1000) ∧
      (fhnJacobian benchmarkA benchmarkMu benchmarkGamma v₁).trace = 0 ∧
      (fhnJacobian benchmarkA benchmarkMu benchmarkGamma v₂).trace = 0 ∧
      0 < (fhnJacobian benchmarkA benchmarkMu benchmarkGamma v₁).det ∧
      0 < (fhnJacobian benchmarkA benchmarkMu benchmarkGamma v₂).det ∧
      Real.sqrt ((1 - benchmarkMu * benchmarkGamma ^ 2) / benchmarkMu) ∈
        Set.Ioo (1111 / 100 : ℝ) (1112 / 100) := by
  have hdisc : (0 : ℝ) < benchmarkA ^ 2 - benchmarkA + 1 - 3 * benchmarkMu * benchmarkGamma := by
    norm_num [benchmarkA, benchmarkGamma, benchmarkMu]
  set d : ℝ := Real.sqrt (benchmarkA ^ 2 - benchmarkA + 1 - 3 * benchmarkMu * benchmarkGamma)
  have hd_sq : d ^ 2 = benchmarkA ^ 2 - benchmarkA + 1 - 3 * benchmarkMu * benchmarkGamma :=
    Real.sq_sqrt hdisc.le
  set v₁ : ℝ := (1 + benchmarkA - d) / 3
  set v₂ : ℝ := (1 + benchmarkA + d) / 3
  have hv₁_quad : 3 * v₁ ^ 2 - 2 * (1 + benchmarkA) * v₁ +
      (benchmarkA + benchmarkMu * benchmarkGamma) = 0 := by
    dsimp [v₁]; linear_combination (1 / 3 : ℝ) * hd_sq
  have hv₂_quad : 3 * v₂ ^ 2 - 2 * (1 + benchmarkA) * v₂ +
      (benchmarkA + benchmarkMu * benchmarkGamma) = 0 := by
    dsimp [v₂]; linear_combination (1 / 3 : ℝ) * hd_sq
  have hhopf₁ := (fhnHopfCondition_iff (a := benchmarkA) (μ := benchmarkMu)
    (γ := benchmarkGamma) (v := v₁) (by norm_num [benchmarkMu])).mpr
    ⟨hv₁_quad, by norm_num [benchmarkMu, benchmarkGamma]⟩
  have hhopf₂ := (fhnHopfCondition_iff (a := benchmarkA) (μ := benchmarkMu)
    (γ := benchmarkGamma) (v := v₂) (by norm_num [benchmarkMu])).mpr
    ⟨hv₂_quad, by norm_num [benchmarkMu, benchmarkGamma]⟩
  have hd_lo : (894 / 1000 : ℝ) < d := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 894 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [benchmarkA, benchmarkGamma, benchmarkMu])
  have hd_hi : d < (895 / 1000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 895 / 1000)]
    exact Real.sqrt_lt_sqrt hdisc.le (by norm_num [benchmarkA, benchmarkGamma, benchmarkMu])
  have hmono := strictMono_fhnSteadyCurrent (a := benchmarkA) (γ := benchmarkGamma)
    (by norm_num [benchmarkGamma]) (by norm_num [benchmarkA, benchmarkGamma])
  have hv₁_exact : v₁ ∈ Set.Ioo (1080 / 10000 : ℝ) (1088 / 10000) := by
    have ha : benchmarkA = 22 / 100 := rfl
    constructor <;> [dsimp [v₁]; dsimp [v₁]] <;> linarith
  have hv₂_exact : v₂ ∈ Set.Ioo (7044 / 10000 : ℝ) (7054 / 10000) := by
    have ha : benchmarkA = 22 / 100 := rfl
    constructor <;> [dsimp [v₂]; dsimp [v₂]] <;> linarith
  have hI₁ : fhnSteadyCurrent benchmarkA benchmarkGamma v₁ ∈
      Set.Ioo (102 / 1000 : ℝ) (103 / 1000) := by
    have h1 := hmono hv₁_exact.1
    have h2 := hmono hv₁_exact.2
    have hev1 : (102 / 1000 : ℝ) < fhnSteadyCurrent benchmarkA benchmarkGamma (1080 / 10000) := by
      rw [fhnSteadyCurrent_eq_poly]; rw [show benchmarkA = 22 / 100 from rfl,
        show benchmarkGamma = 118 / 100 from rfl]; norm_num
    have hev2 : fhnSteadyCurrent benchmarkA benchmarkGamma (1088 / 10000) < (103 / 1000 : ℝ) := by
      rw [fhnSteadyCurrent_eq_poly]; rw [show benchmarkA = 22 / 100 from rfl,
        show benchmarkGamma = 118 / 100 from rfl]; norm_num
    exact ⟨by linarith, by linarith⟩
  have hI₂ : fhnSteadyCurrent benchmarkA benchmarkGamma v₂ ∈
      Set.Ioo (496 / 1000 : ℝ) (497 / 1000) := by
    have h1 := hmono hv₂_exact.1
    have h2 := hmono hv₂_exact.2
    have hev1 : (496 / 1000 : ℝ) < fhnSteadyCurrent benchmarkA benchmarkGamma (7044 / 10000) := by
      rw [fhnSteadyCurrent_eq_poly]; rw [show benchmarkA = 22 / 100 from rfl,
        show benchmarkGamma = 118 / 100 from rfl]; norm_num
    have hev2 : fhnSteadyCurrent benchmarkA benchmarkGamma (7054 / 10000) < (497 / 1000 : ℝ) := by
      rw [fhnSteadyCurrent_eq_poly]; rw [show benchmarkA = 22 / 100 from rfl,
        show benchmarkGamma = 118 / 100 from rfl]; norm_num
    exact ⟨by linarith, by linarith⟩
  have hω : Real.sqrt ((1 - benchmarkMu * benchmarkGamma ^ 2) / benchmarkMu) ∈
      Set.Ioo (1111 / 100 : ℝ) (1112 / 100) := by
    constructor
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1111 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [benchmarkMu, benchmarkGamma])
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1112 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num [benchmarkMu, benchmarkGamma])
        (by norm_num [benchmarkMu, benchmarkGamma])
  exact ⟨v₁, v₂, by linarith [hv₁_exact.2, hv₂_exact.1], hI₁, hI₂,
    hhopf₁.1, hhopf₂.1, hhopf₁.2, hhopf₂.2, hω⟩

private lemma benchmark_solve_unique_eq_interval {I lo hi : ℝ} (hlo : lo ≤ hi)
    (hI_lo : fhnSteadyCurrent benchmarkA benchmarkGamma lo < I)
    (hI_hi : I < fhnSteadyCurrent benchmarkA benchmarkGamma hi) :
    ∃! p : ℝ × ℝ, fhnField benchmarkA benchmarkMu benchmarkGamma I p = 0 ∧
      p.1 ∈ Set.Ioo lo hi := by
  have hcont : ContinuousOn (fhnSteadyCurrent benchmarkA benchmarkGamma) (Set.Icc lo hi) :=
    continuous_iff_continuousAt.mpr
      (fun v ↦ (hasDerivAt_fhnSteadyCurrent benchmarkA benchmarkGamma v).continuousAt)
      |>.continuousOn
  obtain ⟨v, hv_mem, hv⟩ := intermediate_value_Icc hlo hcont ⟨hI_lo.le, hI_hi.le⟩
  have hv_oo : v ∈ Set.Ioo lo hi := by
    refine ⟨lt_of_le_of_ne hv_mem.1 ?_, lt_of_le_of_ne hv_mem.2 ?_⟩
    · intro heq; subst heq; exact lt_irrefl _ (hv ▸ hI_lo)
    · intro heq; subst heq; exact lt_irrefl _ (hv ▸ hI_hi)
  refine ⟨(v, v / benchmarkGamma),
    ⟨(fhnField_eq_zero_iff_steadyCurrent (by norm_num [benchmarkMu])
      (by norm_num [benchmarkGamma]) (v, v / benchmarkGamma)).mpr ⟨rfl, hv⟩, hv_oo⟩,
    fun q ⟨hq, _⟩ ↦ ?_⟩
  obtain ⟨p0, _, hp0_uniq⟩ := benchmark_existsUnique_equilibrium I
  exact (hp0_uniq q hq).trans (hp0_uniq (v, v / benchmarkGamma)
    ((fhnField_eq_zero_iff_steadyCurrent (by norm_num [benchmarkMu])
      (by norm_num [benchmarkGamma]) (v, v / benchmarkGamma)).mpr ⟨rfl, hv⟩)).symm

private lemma benchmark_fhnNonlinDeriv_bounds {v lo hi fpLo fpHi : ℝ}
    (hv : v ∈ Set.Ioo lo hi) (h0 : 0 ≤ lo)
    (hlo_fp : fpLo < -3 * hi ^ 2 + 2 * (1 + benchmarkA) * lo - benchmarkA)
    (hhi_fp : -3 * lo ^ 2 + 2 * (1 + benchmarkA) * hi - benchmarkA < fpHi) :
    fpLo < fhnNonlinDeriv benchmarkA v ∧ fhnNonlinDeriv benchmarkA v < fpHi := by
  have h1 : lo ^ 2 < v ^ 2 := by nlinarith [hv.1, hv.2]
  have h2 : v ^ 2 < hi ^ 2 := by nlinarith [hv.1, hv.2]
  have ha : benchmarkA = 22 / 100 := rfl
  rw [fhnNonlinDeriv_def]
  constructor <;> nlinarith [hv.1, hv.2]

private lemma benchmark_eq_interval_data {I lo hi wLo wHi fpLo fpHi : ℝ} (hlo : lo ≤ hi)
    (h0 : 0 ≤ lo)
    (hI_lo : lo ^ 3 - (1 + benchmarkA) * lo ^ 2 + (benchmarkA + 1 / benchmarkGamma) * lo < I)
    (hI_hi : I < hi ^ 3 - (1 + benchmarkA) * hi ^ 2 + (benchmarkA + 1 / benchmarkGamma) * hi)
    (hwLo : wLo < lo / benchmarkGamma) (hwHi : hi / benchmarkGamma < wHi)
    (hlo_fp : fpLo < -3 * hi ^ 2 + 2 * (1 + benchmarkA) * lo - benchmarkA)
    (hhi_fp : -3 * lo ^ 2 + 2 * (1 + benchmarkA) * hi - benchmarkA < fpHi) :
    ∃ p : ℝ × ℝ,
      (∀ q : ℝ × ℝ, fhnField benchmarkA benchmarkMu benchmarkGamma I q = 0 ∧
        q.1 ∈ Set.Ioo lo hi → q = p) ∧
      fhnField benchmarkA benchmarkMu benchmarkGamma I p = 0 ∧
      p.1 ∈ Set.Ioo lo hi ∧
      p.2 ∈ Set.Ioo wLo wHi ∧
      p.2 = p.1 / benchmarkGamma ∧
      fhnSteadyCurrent benchmarkA benchmarkGamma p.1 = I ∧
      fpLo < fhnNonlinDeriv benchmarkA p.1 ∧
      fhnNonlinDeriv benchmarkA p.1 < fpHi := by
  obtain ⟨p, ⟨hp_eq, hp_oo⟩, hp_uniq⟩ := benchmark_solve_unique_eq_interval (I := I) hlo
    (by rw [fhnSteadyCurrent_eq_poly]; exact hI_lo)
    (by rw [fhnSteadyCurrent_eq_poly]; exact hI_hi)
  have hp_sc := (fhnField_eq_zero_iff_steadyCurrent (by norm_num [benchmarkMu])
    (by norm_num [benchmarkGamma]) p).mp hp_eq
  have hg : (0 : ℝ) < benchmarkGamma := by norm_num [benchmarkGamma]
  have hp2 : p.2 ∈ Set.Ioo wLo wHi := by
    rw [hp_sc.1]
    constructor
    · exact hwLo.trans ((div_lt_div_iff_of_pos_right hg).mpr hp_oo.1)
    · exact ((div_lt_div_iff_of_pos_right hg).mpr hp_oo.2).trans hwHi
  obtain ⟨hfp_lo, hfp_hi⟩ :=
    benchmark_fhnNonlinDeriv_bounds hp_oo h0 hlo_fp hhi_fp
  exact ⟨p, hp_uniq, hp_eq, hp_oo, hp2, hp_sc.1, hp_sc.2, hfp_lo, hfp_hi⟩

/-- Benchmark case `I = 0.05` (lines 263, 273): the unique equilibrium `(v_*, ω_*)` satisfies
`v_* ∈ (0.049, 0.050)`, `ω_* ∈ (0.041, 0.043)`, is locally asymptotically stable, and is a stable
focus/spiral (`M.trace < 0`, `0 < M.det`, `M.trace ^ 2 < 4 * M.det`, non-real complex conjugate
eigenvalues). -/
theorem benchmark_I005_stableFocus :
    let I : ℝ := 5 / 100
    ∃! p : ℝ × ℝ, fhnField benchmarkA benchmarkMu benchmarkGamma I p = 0 ∧
      p.1 ∈ Set.Ioo (49 / 1000 : ℝ) (50 / 1000) ∧
      p.2 ∈ Set.Ioo (41 / 1000 : ℝ) (43 / 1000) ∧
      ODE.IsLocallyAsymptoticallyStable (fhnField benchmarkA benchmarkMu benchmarkGamma I) p ∧
      ((fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace < 0 ∧
       0 < (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).det ∧
       (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace ^ 2 <
         4 * (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).det) ∧
      ∃ ω > 0, ∀ lam : ℂ, ((fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).map
        Complex.ofReal).charpoly.eval lam = 0 ↔
          lam = ⟨(fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace / 2, ω⟩ ∨
          lam = ⟨(fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace / 2, -ω⟩ := by
  intro I
  obtain ⟨p, hp_uniq, hp_eq, hp_oo, hp2, hp2_eq, hp_sc, hfp_lo, hfp_hi⟩ :=
    benchmark_eq_interval_data (I := I) (lo := 49 / 1000) (hi := 50 / 1000) (wLo := 41 / 1000)
      (wHi := 43 / 1000) (fpLo := -12 / 100) (fpHi := -9 / 100) (by norm_num) (by norm_num)
      (by norm_num [benchmarkA, benchmarkGamma, I]) (by norm_num [benchmarkA, benchmarkGamma, I])
      (by norm_num [benchmarkGamma]) (by norm_num [benchmarkGamma])
      (by norm_num [benchmarkA]) (by norm_num [benchmarkA])
  have htr : (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace < 0 := by
    rw [fhnJacobian_trace, show benchmarkMu = 8 / 1000 from rfl,
      show benchmarkGamma = 118 / 100 from rfl]; linarith
  have hdet : 0 < (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).det := by
    rw [fhnJacobian_det, show benchmarkMu = 8 / 1000 from rfl,
      show benchmarkGamma = 118 / 100 from rfl]; linarith
  have hdisc : (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace ^ 2 <
      4 * (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).det := by
    rw [fhnJacobian_trace, fhnJacobian_det, show benchmarkMu = 8 / 1000 from rfl,
      show benchmarkGamma = 118 / 100 from rfl]; nlinarith
  have hstab : ODE.IsLocallyAsymptoticallyStable
      (fhnField benchmarkA benchmarkMu benchmarkGamma I) p := by
    rw [show p = (p.1, p.1 / benchmarkGamma) from Prod.ext rfl hp2_eq]
    exact fhnEquilibrium_stable_of_trace_neg hp_sc (by norm_num [benchmarkMu])
      (by norm_num [benchmarkGamma]) htr hdet
  have hfocus := ODE.charpoly_finTwo_stableFocus htr hdisc
  exact ⟨p, ⟨hp_eq, hp_oo, hp2, hstab, ⟨htr, hdet, hdisc⟩, ⟨_, hfocus.1, hfocus.2.2.2.2.2.2⟩⟩,
    fun q ⟨hq_eq, hq_oo, _⟩ ↦ hp_uniq q ⟨hq_eq, hq_oo⟩⟩

/-- Benchmark case `I = 0.2` (lines 263, 273): the unique equilibrium `(v_*, ω_*)` satisfies
`v_* ∈ (0.240, 0.241)`, `ω_* ∈ (0.203, 0.205)`, and its Jacobian has two distinct strictly
positive real eigenvalues (unstable node). -/
theorem benchmark_I020_unstableNode :
    let I : ℝ := 2 / 10
    ∃! p : ℝ × ℝ, fhnField benchmarkA benchmarkMu benchmarkGamma I p = 0 ∧
      p.1 ∈ Set.Ioo (240 / 1000 : ℝ) (241 / 1000) ∧
      p.2 ∈ Set.Ioo (203 / 1000 : ℝ) (205 / 1000) ∧
      (0 < (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace ∧
       0 < (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).det ∧
       4 * (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).det <
         (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace ^ 2) ∧
      ∃ r₁ r₂ : ℝ, 0 < r₂ ∧ r₂ < r₁ ∧
        ∀ lam : ℂ, ((fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).map
          Complex.ofReal).charpoly.eval lam = 0 ↔ lam = (r₁ : ℂ) ∨ lam = (r₂ : ℂ) := by
  intro I
  obtain ⟨p, hp_uniq, hp_eq, hp_oo, hp2, _, _, hfp_lo, hfp_hi⟩ :=
    benchmark_eq_interval_data (I := I) (lo := 240 / 1000) (hi := 241 / 1000) (wLo := 203 / 1000)
      (wHi := 205 / 1000) (fpLo := 19 / 100) (fpHi := 20 / 100) (by norm_num) (by norm_num)
      (by norm_num [benchmarkA, benchmarkGamma, I]) (by norm_num [benchmarkA, benchmarkGamma, I])
      (by norm_num [benchmarkGamma]) (by norm_num [benchmarkGamma])
      (by norm_num [benchmarkA]) (by norm_num [benchmarkA])
  set M := fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1
  have htr : 0 < M.trace := by
    dsimp [M]; rw [fhnJacobian_trace, show benchmarkMu = 8 / 1000 from rfl,
      show benchmarkGamma = 118 / 100 from rfl]; linarith
  have hdet : 0 < M.det := by
    dsimp [M]; rw [fhnJacobian_det, show benchmarkMu = 8 / 1000 from rfl,
      show benchmarkGamma = 118 / 100 from rfl]; linarith
  have hdisc : 4 * M.det < M.trace ^ 2 := by
    dsimp [M]; rw [fhnJacobian_trace, fhnJacobian_det, show benchmarkMu = 8 / 1000 from rfl,
      show benchmarkGamma = 118 / 100 from rfl]; nlinarith
  have hneg := ODE.charpoly_finTwo_stableNode (M := -M)
    (by simpa [Matrix.trace_neg] using neg_neg_of_pos htr)
    (by simpa [Matrix.det_neg] using hdet)
    (by simpa [Matrix.trace_neg, Matrix.det_neg] using hdisc)
  set s : ℝ := Real.sqrt ((-M).trace ^ 2 - 4 * (-M).det)
  set r₁ : ℝ := -(((-M).trace - s) / 2)
  set r₂ : ℝ := -(((-M).trace + s) / 2)
  have hr_pos : 0 < r₂ := by dsimp [r₂]; linarith [hneg.2.1]
  have hr_lt : r₂ < r₁ := by dsimp [r₁, r₂]; linarith [hneg.1]
  have heig : ∀ lam : ℂ, (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam = (r₁ : ℂ) ∨ lam = (r₂ : ℂ) := by
    intro lam
    have hneg_eval := hneg.2.2.2 (-lam)
    have hsub1 : (M.map Complex.ofReal).charpoly.eval lam = 0 ↔
        lam ^ 2 - (M.trace : ℂ) * lam + (M.det : ℂ) = 0 := by
      rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
        ← Matrix.trace_fin_two, ← Matrix.det_fin_two]
    have hsub2 : ((-M).map Complex.ofReal).charpoly.eval (-lam) = 0 ↔
        (-lam) ^ 2 - ((-M).trace : ℂ) * (-lam) + ((-M).det : ℂ) = 0 := by
      rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
        ← Matrix.trace_fin_two, ← Matrix.det_fin_two]
    have hquad_iff : lam ^ 2 - (M.trace : ℂ) * lam + (M.det : ℂ) = 0 ↔
        (-lam) ^ 2 - ((-M).trace : ℂ) * (-lam) + ((-M).det : ℂ) = 0 := by
      rw [Matrix.trace_neg, Matrix.det_neg, Fintype.card_fin]
      have hdet_eq : ((-1 : ℝ) ^ 2 * M.det : ℝ) = M.det := by norm_num
      rw [hdet_eq]
      push_cast
      constructor <;> intro h <;> linear_combination h
    rw [hsub1.trans (hquad_iff.trans hsub2.symm), hneg_eval]
    constructor <;> rintro (h | h)
    · right; have h' := congrArg Neg.neg h; simpa [r₂] using h'
    · left; have h' := congrArg Neg.neg h; simpa [r₁] using h'
    · right; have h' := congrArg Neg.neg h; simpa [r₁] using h'
    · left; have h' := congrArg Neg.neg h; simpa [r₂] using h'
  exact ⟨p, ⟨hp_eq, hp_oo, hp2, ⟨htr, hdet, hdisc⟩, ⟨r₁, r₂, hr_pos, hr_lt, heig⟩⟩,
    fun q ⟨hq_eq, hq_oo, _⟩ ↦ hp_uniq q ⟨hq_eq, hq_oo⟩⟩

/-- Benchmark case `I = 0.6` (lines 263, 273): the unique equilibrium `(v_*, ω_*)` satisfies
`v_* ∈ (0.814, 0.815)`, `ω_* ∈ (0.689, 0.691)`, is locally asymptotically stable, and is a stable
node (`M.trace < 0`, `0 < M.det`, `4 * M.det < M.trace ^ 2`, two distinct strictly negative real
eigenvalues). -/
theorem benchmark_I060_stableNode :
    let I : ℝ := 6 / 10
    ∃! p : ℝ × ℝ, fhnField benchmarkA benchmarkMu benchmarkGamma I p = 0 ∧
      p.1 ∈ Set.Ioo (814 / 1000 : ℝ) (815 / 1000) ∧
      p.2 ∈ Set.Ioo (689 / 1000 : ℝ) (691 / 1000) ∧
      ODE.IsLocallyAsymptoticallyStable (fhnField benchmarkA benchmarkMu benchmarkGamma I) p ∧
      ((fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace < 0 ∧
       0 < (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).det ∧
       4 * (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).det <
         (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace ^ 2) ∧
      ∃ r₁ r₂ : ℝ, r₂ < r₁ ∧ r₁ < 0 ∧
        ∀ lam : ℂ, ((fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).map
          Complex.ofReal).charpoly.eval lam = 0 ↔ lam = (r₁ : ℂ) ∨ lam = (r₂ : ℂ) := by
  intro I
  obtain ⟨p, hp_uniq, hp_eq, hp_oo, hp2, hp2_eq, hp_sc, hfp_lo, hfp_hi⟩ :=
    benchmark_eq_interval_data (I := I) (lo := 814 / 1000) (hi := 815 / 1000) (wLo := 689 / 1000)
      (wHi := 691 / 1000) (fpLo := -23 / 100) (fpHi := -21 / 100) (by norm_num) (by norm_num)
      (by norm_num [benchmarkA, benchmarkGamma, I]) (by norm_num [benchmarkA, benchmarkGamma, I])
      (by norm_num [benchmarkGamma]) (by norm_num [benchmarkGamma])
      (by norm_num [benchmarkA]) (by norm_num [benchmarkA])
  have htr : (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace < 0 := by
    rw [fhnJacobian_trace, show benchmarkMu = 8 / 1000 from rfl,
      show benchmarkGamma = 118 / 100 from rfl]; linarith
  have hdet : 0 < (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).det := by
    rw [fhnJacobian_det, show benchmarkMu = 8 / 1000 from rfl,
      show benchmarkGamma = 118 / 100 from rfl]; linarith
  have hdisc : 4 * (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).det <
      (fhnJacobian benchmarkA benchmarkMu benchmarkGamma p.1).trace ^ 2 := by
    rw [fhnJacobian_trace, fhnJacobian_det, show benchmarkMu = 8 / 1000 from rfl,
      show benchmarkGamma = 118 / 100 from rfl]; nlinarith
  have hstab : ODE.IsLocallyAsymptoticallyStable
      (fhnField benchmarkA benchmarkMu benchmarkGamma I) p := by
    rw [show p = (p.1, p.1 / benchmarkGamma) from Prod.ext rfl hp2_eq]
    exact fhnEquilibrium_stable_of_trace_neg hp_sc (by norm_num [benchmarkMu])
      (by norm_num [benchmarkGamma]) htr hdet
  have hnode := ODE.charpoly_finTwo_stableNode htr hdet hdisc
  exact ⟨p, ⟨hp_eq, hp_oo, hp2, hstab, ⟨htr, hdet, hdisc⟩, ⟨_, _, hnode.1, hnode.2.1, hnode.2.2.2⟩⟩,
    fun q ⟨hq_eq, hq_oo, _⟩ ↦ hp_uniq q ⟨hq_eq, hq_oo⟩⟩

end Benchmark

end Papers.arxiv_2501_18013

end
