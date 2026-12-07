module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02136.SteadyStateFlat
public import Papers.arxiv_2502_02136.NumericalMethods
public import Papers.arxiv_2502_02136.BifurcationSpectrum
public import Papers.arxiv_2502_02136.TrivialityBand

/-!
# Concrete Counterexamples and Repaired Statements for `arXiv:2502.02136v2`

This module formalizes concrete counterexamples on genuine mathematical objects for the four minor
sign/coefficient discrepancies documented under `## Formalization Notes` in
`Papers/arxiv_2502_02136/README.md` for `article_1.tex`
(`arXiv:2502.02136v2`).
-/

public section

namespace Papers.arxiv_2502_02136

/-! ### 1. Proposition 3 (`prop:1443`, `article_1.tex:572`):
Intermediate Threshold Signs for $\beta > 0$ -/

/-- Counterexample refuting the intermediate deduction at `article_1.tex:572` in the proof of
Proposition 3 (`prop:1443`): for any $\beta > 0$, $F > 0$, and ring-shaped triviality thresholds
$\alpha_{0\star} < 0 < \alpha_0^\star$, both branches of the printed intermediate condition
$\alpha < -\alpha_{0\star}$ and $\alpha > 2F^2 - \alpha_0^\star$ fail to ensure that
$\mathrm{sign}(-\beta)(\alpha - e) \notin [\alpha_{0\star}, \alpha_0^\star]$ across all
$e = \frac{1}{\pi}\|\psi\|^2 \in (0, 2F^2]$:
- taking $\alpha = 0$ and $e = \min(F^2, \alpha_0^\star) \in (0, 2F^2]$ satisfies
  $\alpha < -\alpha_{0\star}$, yet $\mathrm{sign}(-\beta)(\alpha - e) = e \in
  [\alpha_{0\star}, \alpha_0^\star]$;
- taking $\alpha = 2F^2$ and $e = 2F^2 \in (0, 2F^2]$ satisfies
  $\alpha > 2F^2 - \alpha_0^\star$, yet $\mathrm{sign}(-\beta)(\alpha - e) = 0 \in
  [\alpha_{0\star}, \alpha_0^\star]$. -/
theorem erratum1_prop1443_intermediate_counterexample
    {β F α₀_substar α₀_star : ℝ} (hβ : 0 < β) (hF : 0 < F)
    (hlo : α₀_substar < 0) (hhi : 0 < α₀_star) :
    (∃ α : ℝ, ∃ e ∈ Set.Ioc 0 (2 * F ^ 2),
      α < -α₀_substar ∧
      (SignType.sign (-β) : ℝ) * (α - e) ∈ Set.Icc α₀_substar α₀_star) ∧
    (∃ α : ℝ, ∃ e ∈ Set.Ioc 0 (2 * F ^ 2),
      α > 2 * F ^ 2 - α₀_star ∧
      (SignType.sign (-β) : ℝ) * (α - e) ∈ Set.Icc α₀_substar α₀_star) := by
  have hsign : (SignType.sign (-β) : ℝ) = -1 := by
    rw [sign_neg (by linarith)]; norm_num
  have hF2_pos : 0 < F ^ 2 := sq_pos_of_pos hF
  refine ⟨⟨0, min (F ^ 2) α₀_star, ?_, by linarith, ?_⟩,
    ⟨2 * F ^ 2, 2 * F ^ 2, ⟨by linarith, le_rfl⟩, by linarith, ?_⟩⟩
  · refine ⟨lt_min hF2_pos hhi, ?_⟩
    exact (min_le_left _ _).trans (by linarith)
  · rw [hsign]
    have he : (-1 : ℝ) * (0 - min (F ^ 2) α₀_star) = min (F ^ 2) α₀_star := by ring
    rw [he]
    refine ⟨?_, min_le_right _ _⟩
    exact hlo.le.trans (lt_min hF2_pos hhi).le
  · rw [hsign]
    have h0 : (-1 : ℝ) * (2 * F ^ 2 - 2 * F ^ 2) = 0 := by ring
    rw [h0]
    exact ⟨hlo.le, hhi.le⟩

/-- Concrete FP-LLE witness illustrating the failure of `article_1.tex:572`: at $\beta = 1$,
$\sigma = 1$, $\alpha = 0$, and $F = \sqrt{13/8}$, the genuine steady-state FP-LLE solution
$\psi(\theta) = \mathrm{flatSolutionOfIntensity}(0, 1, F, 1/2)$ satisfies
$\frac{1}{\pi}\|\psi\|^2 = 1 \in (0, 2F^2]$ and $\alpha < -\alpha_{0\star}$ for every
$\alpha_{0\star} < 0$, yet for any $\alpha_0^\star \ge 1$ we have
$\mathrm{sign}(-\beta)(\alpha - \frac{1}{\pi}\|\psi\|^2) = 1 \in
[\alpha_{0\star}, \alpha_0^\star]$. -/
theorem erratum1_prop1443_intermediate_fp_witness
    {α₀_substar α₀_star : ℝ} (hlo : α₀_substar < 0) (hhi : 1 ≤ α₀_star) :
    let F : ℝ := Real.sqrt (13 / 8)
    let ψ : ℝ → ℂ := fun _ ↦ flatSolutionOfIntensity 0 1 F (1 / 2)
    IsSteadyStateLLE 1 0 1 F ψ ∧
      energyNormSq ψ / Real.pi = 1 ∧
      (0 : ℝ) < -α₀_substar ∧
      (SignType.sign (-1 : ℝ) : ℝ) * (0 - energyNormSq ψ / Real.pi) ∈
        Set.Icc α₀_substar α₀_star := by
  intro F ψ
  have hFsq : F ^ 2 = 13 / 8 := Real.sq_sqrt (by norm_num)
  have hspec := flatSolutionOfIntensity_spec 1 0 1 F (1 / 2) (by norm_num) (by
    rw [flatCubicMap_def, hFsq]; norm_num)
  have henergy : energyNormSq ψ / Real.pi = 1 := by
    rw [energyNormSq_def]
    simp only [ψ, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul]
    have hsq : ‖flatSolutionOfIntensity 0 1 F (1 / 2)‖ ^ 2 = 1 / 2 := hspec.2.1
    rw [hsq]
    field_simp [Real.pi_ne_zero]
  have hsign : (SignType.sign (-1 : ℝ) : ℝ) = -1 := by
    rw [sign_neg (by norm_num)]; norm_num
  refine ⟨hspec.2.2, henergy, by linarith, ?_⟩
  rw [henergy, hsign]
  have h1 : (-1 : ℝ) * (0 - 1) = 1 := by ring
  rw [h1]
  exact ⟨by linarith, hhi⟩

/-- Sharp repaired intermediate condition for Proposition 3 (`prop:1443`, `article_1.tex:572`)
when $\beta > 0$: replacing $-\alpha_{0\star}$ and $-\alpha_0^\star$ by $-\alpha_0^\star$ and
$-\alpha_{0\star}$ (matching the merged thresholds $\alpha_{1\star} = \alpha_{0\star} - 2F^2$ and
$\alpha_1^\star = \alpha_0^\star$ at `article_1.tex:579--580`), every $e \in [0, 2F^2]$ satisfies
$\mathrm{sign}(-\beta)(\alpha - e) \notin [\alpha_{0\star}, \alpha_0^\star]$. -/
theorem erratum1_prop1443_intermediate_repaired
    {β F α₀_substar α₀_star α e : ℝ} (hβ : 0 < β)
    (he : e ∈ Set.Icc 0 (2 * F ^ 2))
    (hα : α < -α₀_star ∨ α > 2 * F ^ 2 - α₀_substar) :
    (SignType.sign (-β) : ℝ) * (α - e) ∉ Set.Icc α₀_substar α₀_star := by
  have hsign : (SignType.sign (-β) : ℝ) = -1 := by
    rw [sign_neg (by linarith)]; norm_num
  rw [hsign, Set.mem_Icc, not_and_or, not_le]
  rcases hα with hlow | hhigh
  · right; linarith [he.1]
  · left; linarith [he.2]

/-! ### 2. Symmetric Split-Step Forced Linear Zero-Mode (`article_1.tex:664`) -/

/-- Counterexample to the sign in the exponent of the forced linear zero-mode formula printed at
`article_1.tex:664`: at $h_k = 1$, $\alpha = 0$, $F = 1$, $\mu_0 = 0$, $t_k = 0$, $t = 1$, the
printed expression $\frac{e^{h_k(1+i\alpha)} - 1}{1 + i\alpha} F$ equals $e^1 - 1$, whereas the
exact solution of $y'(t) = -(1 + i\alpha) y(t) + F$ with $y(0) = 0$
(`splitStepForcedZeroMode 0 1 0 0 1`) is $1 - e^{-1} \ne e^1 - 1$. -/
theorem erratum2_splitStep_zero_mode_counterexample :
    splitStepForcedZeroMode 0 1 0 0 1 = 1 - Complex.exp (-1) ∧
      splitStepForcedZeroMode 0 1 0 0 1 ≠
        (Complex.exp ((1 : ℂ) * (1 + Complex.I * 0)) - 1) / (1 + Complex.I * 0) * 1 := by
  have hval : splitStepForcedZeroMode 0 1 0 0 1 = 1 - Complex.exp (-1) := by
    rw [splitStepForcedZeroMode_def]
    simp
  refine ⟨hval, ?_⟩
  rw [hval]
  simp only [mul_zero, add_zero, div_one, mul_one]
  intro heq
  have h1c : Complex.exp (-1) = ((Real.exp (-1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.ofReal_exp]
  have h2c : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, Complex.ofReal_exp]
  rw [h1c, h2c] at heq
  have hre := congr_arg Complex.re heq
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
  have h1 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  linarith only [hre, h1, h2]

/-! ### 3. $\alpha$-Continuation Bifurcation Quartic (`\eqref{eq:1657}`, `article_1.tex:924`) -/

/-- The quartic polynomial printed at `\eqref{eq:1657}` (`article_1.tex:924`) with $k^3$ in the
cubic term: $4 X^4 + s \cdot 4\beta k^3 X^3 + (\beta^2 k^4 + 8) X^2 + s (4\beta k^2 + 8 F^2) X +
(\beta^2 k^4 + 4\beta k^2 F^2 + 4)$ for $s \in \{-1, +1\}$. -/
@[expose] noncomputable def printedAlphaQuartic (β F s : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  4 * x ^ 4 +
    s * (4 * β * (k : ℝ) ^ 3) * x ^ 3 +
    (β ^ 2 * (k : ℝ) ^ 4 + 8) * x ^ 2 +
    s * (4 * β * (k : ℝ) ^ 2 + 8 * F ^ 2) * x +
    (β ^ 2 * (k : ℝ) ^ 4 + 4 * β * (k : ℝ) ^ 2 * F ^ 2 + 4)

/-- Counterexample to `\eqref{eq:1657}` (`article_1.tex:924`): at $\beta = 1$, $\sigma = 0$,
$F = \sqrt{10}$, $k = 2$, $r = 3$, $\rho_\bullet = 1$, and $\alpha = 4$, the genuine bifurcation
dispersion relation `dispersionRelCont 1 4 0 1 2` holds and the repaired quartic
`bpAlphaQuarticMinus` vanishes at $X = 3$, whereas `printedAlphaQuartic` with $k^3$ evaluates to
$1872 \ne 0$ for $s = 1$ and $-432 \ne 0$ for $s = -1$. -/
theorem erratum3_alpha_quartic_counterexample :
    let F : ℝ := Real.sqrt 10
    dispersionRelCont 1 4 0 1 2 ∧
      Polynomial.eval 3 (bpAlphaQuarticMinus 1 F 2) = 0 ∧
      printedAlphaQuartic 1 F 1 2 3 ≠ 0 ∧
      printedAlphaQuartic 1 F (-1) 2 3 ≠ 0 := by
  intro F
  have hFsq : F ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hdisp : dispersionRelCont 1 4 0 1 2 := by
    refine ⟨by norm_num, le_rfl, ?_⟩
    left
    norm_num
  have h1 : F ^ 2 / (1 + (3 : ℝ) ^ 2) = 1 := by rw [hFsq]; norm_num
  have hiff := dispersionRelCont_alpha_iff_quartic (β := 1) (α := 4) (σ := 0) (F := F) (r := 3)
    (k := 2) (by norm_num)
    (by rw [h1])
    (by
      left
      rw [h1]
      have h2 : Real.sqrt (F ^ 2 / 1 - 1) = 3 := by
        rw [hFsq, show (10 : ℝ) / 1 - 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2]
      norm_num)
  rw [h1] at hiff
  have hroot : Polynomial.eval 3 (bpAlphaQuarticMinus 1 F 2) = 0 := by
    rcases hiff.mp hdisp with ⟨_, hr⟩ | ⟨hbad, _⟩
    · have habs : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
      rw [habs] at hr
      exact hr
    · norm_num at hbad
  refine ⟨hdisp, hroot, ?_, ?_⟩
  · dsimp only [printedAlphaQuartic]
    rw [hFsq]
    norm_num
  · dsimp only [printedAlphaQuartic]
    rw [hFsq]
    norm_num

/-! ### 4. Discrete Flat Jacobian Similarity Coefficient (`\eqref{eq:MN+JN+KN}`,
`article_1.tex:1375, 1400`) -/

/-- Counterexample to the factor $\frac{2\sigma}{N}$ printed in `article_1.tex:1375` and
`\eqref{eq:MN+JN+KN}` (`article_1.tex:1400`): at $N = 4$, $\sigma = 1$, $\rho_\bullet = 1$,
$\beta = 1$, $\alpha = 0$, $h = 1$, the action of the similarity-transformed discrete Jacobian
`discSimilarityTarget 1 0 1 1 1 4` on the $k = 0$ mode `(circulantCosVec 4 0, 0)` has first
component $\frac{1}{2}\omega_{4,0} + 9$, matching `\eqref{eq:LNk}` (`article_1.tex:1427`,
$4\sigma\rho_\bullet \delta_{0k}$), whereas replacing $\frac{4\sigma}{N}$ by $\frac{2\sigma}{N}$
shifts the $k = 0$ action by $-2\sigma\rho_\bullet = -2$ to
$\frac{1}{2}\omega_{4,0} + 7 \ne \frac{1}{2}\omega_{4,0} + 9$. -/
theorem erratum4_discrete_similarity_counterexample :
    ((discSimilarityTarget 1 0 1 1 1 4).mulVec
      (Sum.elim ((1 : ℝ) • circulantCosVec 4 0) ((0 : ℝ) • circulantCosVec 4 0)))
      (Sum.inl 0) = (1 / 2) * discWaveNumber 1 4 0 + 9 ∧
    ((discSimilarityTarget 1 0 1 1 1 4).mulVec
      (Sum.elim ((1 : ℝ) • circulantCosVec 4 0) ((0 : ℝ) • circulantCosVec 4 0)))
      (Sum.inl 0) - 2 * (1 : ℝ) * (1 : ℝ) ≠
    ((discSimilarityTarget 1 0 1 1 1 4).mulVec
      (Sum.elim ((1 : ℝ) • circulantCosVec 4 0) ((0 : ℝ) • circulantCosVec 4 0)))
      (Sum.inl 0) := by
  have hmode := discSimilarityTarget_mulVec_cos (by decide : 3 ≤ 4) (by decide : 0 < 4)
    1 0 1 1 1 1 0
  have hcos : circulantCosVec 4 0 0 = 1 := by
    change Real.cos (2 * ((0 : ℕ) : ℝ) * ((0 : Fin 4) : ℝ) * Real.pi / (4 : ℕ)) = 1
    simp
  have hval : ((discSimilarityTarget 1 0 1 1 1 4).mulVec
      (Sum.elim ((1 : ℝ) • circulantCosVec 4 0) ((0 : ℝ) • circulantCosVec 4 0)))
      (Sum.inl 0) = (1 / 2) * discWaveNumber 1 4 0 + 9 := by
    rw [hmode]
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      discBifBlock_apply_zero_zero, discBifBlock_apply_zero_one, ↓reduceIte,
      hcos, mul_one, mul_zero, add_zero]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  linarith

end Papers.arxiv_2502_02136
