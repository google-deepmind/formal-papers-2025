module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nelson, Behrouz Farhang-Boroujeny,
   "Theoretical Analysis of Multi-coding with Arbitrary Correlations Among the Codes",
   arXiv:2503.07765 (v3), https://arxiv.org/abs/2503.07765. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07765.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Analytical Insights and High-SNR Asymptotics of Correlated Multi-Coding

This module formalizes Section VI (`sec:discussion`), Figure 3 (`simplexD3.pdf`), and
Appendix A (`app:ts_ratio`), covering equations (73)–(86) of `arXiv:2503.07765v3`.

## Main declarations

- `Papers.arxiv_2503_07765.simplexCorr`: the simplex cross-correlation
  $\eta = -\frac{1}{M - 1}$, eigenvalue degeneration ($\lambda_0 = 0$,
  $\lambda_i = \frac{M}{M - 1}$), and monotonicity of the equi-correlated correct-detection
  integral with respect to $\eta$.
- `Papers.arxiv_2503_07765.simplex3Vec`,
  `Papers.arxiv_2503_07765.simplex3_minDist_eq_sqrt3`, and
  `Papers.arxiv_2503_07765.quasiBiorthoSimplex3_minDist_eq_one`: minimum Euclidean distance
  reduction from $\sqrt{3}$ to $1$ when extending a 3-symbol simplex code to a 6-symbol
  quasi-biorthogonal code (Figure 3).
- `Papers.arxiv_2503_07765.pairCorrRho0`, `Papers.arxiv_2503_07765.pairCorrRho1`, and
  `Papers.arxiv_2503_07765.symmUnionBound`: symmetric union bound
  $P_{\mathrm{ub}}(\boldsymbol{\kappa})$ as a function of pairwise cross-correlations
  $\kappa_{i,j} = \mathbf{s}_i^{\mathsf{T}}\mathbf{s}_j$ (equations (75)–(77)).
- `Papers.arxiv_2503_07765.taylorCurvatureAlpha`,
  `Papers.arxiv_2503_07765.hasDerivAt_pairCorrTerm_zero`, and
  `Papers.arxiv_2503_07765.hasDerivAt_deriv_pairCorrTerm_zero`: vanishing first derivative
  $\nabla_{\boldsymbol{\kappa}} P_{\mathrm{ub}}(\mathbf{0}) = \mathbf{0}$ and diagonal second
  derivative $\nabla^2_{\boldsymbol{\kappa}} P_{\mathrm{ub}}(\mathbf{0}) = \alpha\mathbf{I}$
  (equations (78)–(81)).
- `Papers.arxiv_2503_07765.symmUnionBound_zero`,
  `Papers.arxiv_2503_07765.symmUnionBound_zero_lt_mills`, and
  `Papers.arxiv_2503_07765.tendsto_alpha_div_symmUnionBound_zero`: evaluation of
  $P_{\mathrm{ub}}(\mathbf{0})$, the Mills' ratio upper bound, and the high-SNR ratio
  $\frac{\alpha / P_{\mathrm{ub}}(\mathbf{0})}{\gamma^2 / (2M(M-1))} \to 1$ as $\gamma \to \infty$
  (equations (83)–(86)).

## Source correspondence

Formalizes Section VI (`sec:discussion`), Figure 3 (`simplexD3.pdf`), and Appendix A
(`app:ts_ratio`) in `non_ortho.tex` (`arXiv:2503.07765v3`). See
`README.md#formalization-notes` for notes on equation (82) and equation (85).
-/

@[expose] public section

namespace Papers.arxiv_2503_07765

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped InnerProductSpace

/-! ### Simplex cross-correlation, eigenvalues, and monotonicity in $\eta$ -/

/-- The minimum valid equi-correlation $\eta_{\mathrm{simplex}} = -\frac{1}{M - 1}$ achieved by
simplex signaling for $M \ge 2$. -/
noncomputable def simplexCorr (M : ℕ) : ℝ :=
  -(1 / ((M : ℝ) - 1))

lemma simplex_eigval0 {M : ℕ} (hM : 2 ≤ M) :
    1 + ((M : ℝ) - 1) * simplexCorr M = 0 := by
  have hM1 : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  simp only [simplexCorr]
  field_simp [hM1]
  ring

lemma simplex_eigvalRest {M : ℕ} (hM : 2 ≤ M) :
    1 - simplexCorr M = (M : ℝ) / ((M : ℝ) - 1) := by
  have hM1 : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  simp only [simplexCorr]
  field_simp [hM1]
  ring

lemma equiCorrEigval0_neg_of_lt_simplex {M : ℕ} (hM : 2 ≤ M) {η : ℝ} (hη : η < simplexCorr M) :
    1 + ((M : ℝ) - 1) * η < 0 := by
  have hM1 : 0 < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  have hmul : ((M : ℝ) - 1) * η < ((M : ℝ) - 1) * simplexCorr M :=
    mul_lt_mul_of_pos_left hη hM1
  linarith [simplex_eigval0 hM]

/-- The equi-correlated correct-detection integral
$\int_{-\infty}^{\infty} f(v_0)\,\Phi(v_0 + \sqrt{2\gamma(1-\eta)})^{M-1}\,dv_0$. -/
noncomputable def equiCorrCorrectIntegral (M : ℕ) (snr η : ℝ) : ℝ :=
  ∫ v₀ : ℝ, stdNormalPDF v₀ * (stdNormalCDF (v₀ + √(2 * snr * (1 - η)))) ^ (M - 1)

private lemma integrable_equiCorrCorrectIntegrand (M : ℕ) (snr η : ℝ) :
    Integrable (fun v₀ : ℝ ↦
      stdNormalPDF v₀ * (stdNormalCDF (v₀ + √(2 * snr * (1 - η)))) ^ (M - 1)) := by
  have h_bdd : Integrable (fun v₀ : ℝ ↦
      (stdNormalCDF (v₀ + √(2 * snr * (1 - η)))) ^ (M - 1) * stdNormalPDF v₀) := by
    refine integrable_stdNormalPDF.bdd_mul (c := 1) ?_ ?_
    · exact ((continuous_stdNormalCDF.comp
        (continuous_id.add continuous_const)).pow (M - 1)).aestronglyMeasurable
    · filter_upwards with v₀
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (stdNormalCDF_pos _).le _)]
      exact pow_le_one₀ (stdNormalCDF_pos _).le (stdNormalCDF_lt_one _).le
  simpa [mul_comm] using h_bdd

/-- Decreasing the equi-correlation $\eta \le 1$ strictly increases the correct-detection
probability for $M \ge 2$ and $\gamma > 0$; in particular, simplex signaling
$\eta = -\frac{1}{M-1}$ uniquely maximizes $P_c$ over $\left[-\frac{1}{M-1}, 1\right]$. -/
theorem equiCorrCorrectIntegral_strictAntiOn_eta {M : ℕ} (hM : 2 ≤ M) {snr : ℝ} (hsnr : 0 < snr) :
    StrictAntiOn (equiCorrCorrectIntegral M snr) (Set.Iic 1) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have h1_sub₁ : 0 ≤ 1 - η₁ := sub_nonneg.mpr hη₁
  have h1_sub₂ : 0 ≤ 1 - η₂ := sub_nonneg.mpr hη₂
  have hsqrt_lt : √(2 * snr * (1 - η₂)) < √(2 * snr * (1 - η₁)) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    nlinarith
  let f₁ : ℝ → ℝ := fun v₀ ↦
    stdNormalPDF v₀ * (stdNormalCDF (v₀ + √(2 * snr * (1 - η₂)))) ^ (M - 1)
  let f₂ : ℝ → ℝ := fun v₀ ↦
    stdNormalPDF v₀ * (stdNormalCDF (v₀ + √(2 * snr * (1 - η₁)))) ^ (M - 1)
  have h_pt_lt : ∀ v₀ : ℝ, f₁ v₀ < f₂ v₀ := by
    intro v₀
    refine mul_lt_mul_of_pos_left ?_ (stdNormalPDF_pos v₀)
    exact pow_lt_pow_left₀ (strictMono_stdNormalCDF (by linarith))
      (stdNormalCDF_pos _).le (Nat.sub_ne_zero_of_lt hM)
  have hf₁ : Integrable f₁ := integrable_equiCorrCorrectIntegrand M snr η₂
  have hf₂ : Integrable f₂ := integrable_equiCorrCorrectIntegrand M snr η₁
  have h_diff_pos : 0 < ∫ v₀ : ℝ, (f₂ v₀ - f₁ v₀) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun v₀ ↦ sub_nonneg.mpr (h_pt_lt v₀).le) (hf₂.sub hf₁)]
    have hsupp : Function.support (fun v₀ : ℝ ↦ f₂ v₀ - f₁ v₀) = Set.univ := by
      ext v₀
      simp [ne_of_gt (sub_pos.mpr (h_pt_lt v₀))]
    rw [hsupp]
    simp
  have h_sub := integral_sub hf₂ hf₁
  change ∫ v₀ : ℝ, f₁ v₀ < ∫ v₀ : ℝ, f₂ v₀
  linarith

/-! ### Simplex vs. quasi-biorthogonal minimum distance for $M = 3$ (Figure 3) -/

/-- The three unit-norm simplex vectors in $\mathbb{R}^2$ forming an equilateral triangle with
pairwise inner products $-\frac{1}{2}$ (Figure 3). -/
noncomputable def simplex3Vec (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k : Fin 2 ↦
    match i.1, k.1 with
    | 0, 0 => 1
    | 0, _ => 0
    | 1, 0 => -(1 / 2)
    | 1, _ => √3 / 2
    | _, 0 => -(1 / 2)
    | _, _ => -(√3 / 2)

lemma simplex3Vec_norm (i : Fin 3) : ‖simplex3Vec i‖ = 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq : ‖simplex3Vec i‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> simp [simplex3Vec, Fin.sum_univ_two, dotProduct] <;> linarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

lemma simplex3Vec_inner_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪simplex3Vec i, simplex3Vec j⟫_ℝ = -(1 / 2) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    (try exact absurd rfl hij) <;>
    dsimp [simplex3Vec, Fin.sum_univ_two, dotProduct] <;>
    norm_num <;>
    linarith

/-- Every distinct pair of symbols in the 3-symbol simplex constellation has Euclidean distance
$\sqrt{3}$ (Figure 3). -/
theorem simplex3_minDist_eq_sqrt3 {i j : Fin 3} (hij : i ≠ j) :
    ‖simplex3Vec i - simplex3Vec j‖ = √3 := by
  have hsq : ‖simplex3Vec i - simplex3Vec j‖ ^ 2 = √3 ^ 2 := by
    rw [norm_sub_sq_real, simplex3Vec_norm i, simplex3Vec_norm j, simplex3Vec_inner_ne hij,
      Real.sq_sqrt (by norm_num)]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 3)).mp hsq

/-- Extending the 3-symbol simplex constellation $\{\mathbf{s}_0, \mathbf{s}_1, \mathbf{s}_2\}$
with its antipodes $\{-\mathbf{s}_0, -\mathbf{s}_1, -\mathbf{s}_2\}$ produces a 6-symbol
quasi-biorthogonal constellation whose minimum distance drops from $\sqrt{3}$ to $1$
(Figure 3). -/
theorem quasiBiorthoSimplex3_minDist_eq_one {i j : Fin 3} (hij : i ≠ j) :
    ‖simplex3Vec i - (-simplex3Vec j)‖ = 1 := by
  have hsq : ‖simplex3Vec i - (-simplex3Vec j)‖ ^ 2 = 1 ^ 2 := by
    rw [sub_neg_eq_add, norm_add_sq_real, simplex3Vec_norm i, simplex3Vec_norm j,
      simplex3Vec_inner_ne hij]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- By contrast, extending an orthonormal 3-vector constellation to a 6-symbol biorthogonal
constellation yields minimum Euclidean distance $\sqrt{2}$. -/
theorem biorthoOrth3_minDist_eq_sqrt2 {L : ℕ} {e : Fin 3 → EuclideanSpace ℝ (Fin L)}
    (he : Orthonormal ℝ e) {i j : Fin 3} (hij : i ≠ j) :
    ‖e i - (-e j)‖ = √2 := by
  have hsq : ‖e i - (-e j)‖ ^ 2 = √2 ^ 2 := by
    rw [sub_neg_eq_add, norm_add_sq_real, he.1 i, he.1 j, he.2 hij, Real.sq_sqrt (by norm_num)]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp hsq

/-! ### Symmetric pair-correlation upper bound $P_{\mathrm{ub}}(\boldsymbol{\kappa})$ (eqs. 75–77)
-/

/-- Pairwise correlation projection $\rho_{i,j,0} = -\sqrt{\frac{1 - \kappa}{2}}$ from
equation (76). -/
noncomputable def pairCorrRho0 (κ : ℝ) : ℝ :=
  -√((1 - κ) / 2)

/-- Pairwise correlation projection $\rho_{i,j,1} = \sqrt{\frac{1 + \kappa}{2}}$ from
equation (76). -/
noncomputable def pairCorrRho1 (κ : ℝ) : ℝ :=
  √((1 + κ) / 2)

lemma pairCorrRho0_sq {κ : ℝ} (hκ : κ ≤ 1) :
    pairCorrRho0 κ ^ 2 = (1 - κ) / 2 := by
  simp only [pairCorrRho0, neg_sq]
  exact Real.sq_sqrt (by linarith)

lemma pairCorrRho1_sq {κ : ℝ} (hκ : -1 ≤ κ) :
    pairCorrRho1 κ ^ 2 = (1 + κ) / 2 := by
  simp only [pairCorrRho1]
  exact Real.sq_sqrt (by linarith)

/-- For unit vectors $\mathbf{s}_i, \mathbf{s}_j$ with
$\kappa = \langle \mathbf{s}_i, \mathbf{s}_j \rangle < 1$,
$\frac{(\mathbf{s}_i - \mathbf{s}_j)^{\mathsf{T}}\mathbf{s}_j}{\|\mathbf{s}_i - \mathbf{s}_j\|} =
-\sqrt{\frac{1 - \kappa}{2}}$ (equation (76), first identity). -/
lemma pairCorrRho0_eq_inner {L : ℕ} {s_i s_j : EuclideanSpace ℝ (Fin L)}
    (hi : ‖s_i‖ = 1) (hj : ‖s_j‖ = 1) (hκ : ⟪s_i, s_j⟫_ℝ < 1) :
    ⟪s_i - s_j, s_j⟫_ℝ / ‖s_i - s_j‖ = pairCorrRho0 ⟪s_i, s_j⟫_ℝ := by
  set κ := ⟪s_i, s_j⟫_ℝ
  have hnum : ⟪s_i - s_j, s_j⟫_ℝ = -(1 - κ) := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hj, one_pow]
    ring
  have hnorm_sq : ‖s_i - s_j‖ ^ 2 = 2 * (1 - κ) := by
    rw [norm_sub_sq_real, hi, hj]
    ring
  have hnorm : ‖s_i - s_j‖ = √(2 * (1 - κ)) :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hnorm_sq.trans (Real.sq_sqrt (by linarith)).symm)
  have hpos : 0 < √((1 - κ) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt2 : √(2 * (1 - κ)) = 2 * √((1 - κ) / 2) := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show √(2 * (1 - κ)) = √(4 * ((1 - κ) / 2)) by ring_nf,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  rw [hnum, hnorm, hsqrt2, pairCorrRho0]
  field_simp [hpos.ne']
  have hsq : √((1 - κ) / 2) ^ 2 = (1 - κ) / 2 := Real.sq_sqrt (by linarith)
  linarith

/-- For unit vectors $\mathbf{s}_i, \mathbf{s}_j$ with
$-1 < \kappa = \langle \mathbf{s}_i, \mathbf{s}_j \rangle$,
$\frac{(\mathbf{s}_i + \mathbf{s}_j)^{\mathsf{T}}\mathbf{s}_j}{\|\mathbf{s}_i + \mathbf{s}_j\|} =
\sqrt{\frac{1 + \kappa}{2}}$ (equation (76), second identity). -/
lemma pairCorrRho1_eq_inner {L : ℕ} {s_i s_j : EuclideanSpace ℝ (Fin L)}
    (hi : ‖s_i‖ = 1) (hj : ‖s_j‖ = 1) (hκ : -1 < ⟪s_i, s_j⟫_ℝ) :
    ⟪s_i + s_j, s_j⟫_ℝ / ‖s_i + s_j‖ = pairCorrRho1 ⟪s_i, s_j⟫_ℝ := by
  set κ := ⟪s_i, s_j⟫_ℝ
  have hnum : ⟪s_i + s_j, s_j⟫_ℝ = 1 + κ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hj, one_pow]
    ring
  have hnorm_sq : ‖s_i + s_j‖ ^ 2 = 2 * (1 + κ) := by
    rw [norm_add_sq_real, hi, hj]
    ring
  have hnorm : ‖s_i + s_j‖ = √(2 * (1 + κ)) :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hnorm_sq.trans (Real.sq_sqrt (by linarith)).symm)
  have hpos : 0 < √((1 + κ) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt2 : √(2 * (1 + κ)) = 2 * √((1 + κ) / 2) := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show √(2 * (1 + κ)) = √(4 * ((1 + κ) / 2)) by ring_nf,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  rw [hnum, hnorm, hsqrt2, pairCorrRho1]
  field_simp [hpos.ne']
  have hsq : √((1 + κ) / 2) ^ 2 = (1 + κ) / 2 := Real.sq_sqrt (by linarith)
  linarith

/-- Single-pair summand $1 - \Phi(\sqrt{\gamma(1 - \kappa)})\Phi(\sqrt{\gamma(1 + \kappa)})$
in the symmetric quasi-biorthogonal union bound (equations (75) and (77)). -/
noncomputable def pairCorrTerm (snr κ : ℝ) : ℝ :=
  1 - stdNormalCDF (√(snr * (1 - κ))) * stdNormalCDF (√(snr * (1 + κ)))

/-- Symmetric quasi-biorthogonal union bound
$P_{\mathrm{ub}}(\boldsymbol{\kappa}) = \frac{2}{M}\sum_{i=0}^{M-1}\sum_{j=i+1}^{M-1}
\left(1 - \Phi(\sqrt{\gamma(1-\kappa_{i,j})})\Phi(\sqrt{\gamma(1+\kappa_{i,j})})\right)$
(equations (75) and (77)). -/
noncomputable def symmUnionBound (M : ℕ) (snr : ℝ) (κ : Fin M → Fin M → ℝ) : ℝ :=
  (2 / (M : ℝ)) * ∑ i : Fin M, ∑ j ∈ Finset.Ioi i, pairCorrTerm snr (κ i j)

private lemma sum_card_Ioi (M : ℕ) :
    (∑ i : Fin M, (Finset.Ioi i).card) * 2 = M * (M - 1) := by
  have h1 : ∀ i : Fin M, (Finset.Ioi i).card = M - 1 - i.1 := by
    intro i
    rw [Fin.card_Ioi]
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ M - 1 - k) M,
    Finset.sum_range_reflect (fun k ↦ k) M, Finset.sum_range_id_mul_two]

/-- Expanded form (equation (77)):
$P_{\mathrm{ub}}(\boldsymbol{\kappa}) = M - 1 - \frac{2}{M}\sum_{i=0}^{M-1}\sum_{j=i+1}^{M-1}
\Phi(\sqrt{\gamma(1-\kappa_{i,j})})\Phi(\sqrt{\gamma(1+\kappa_{i,j})})$. -/
theorem symmUnionBound_eq_sub_prod {M : ℕ} (hM : 1 ≤ M) (snr : ℝ) (κ : Fin M → Fin M → ℝ) :
    symmUnionBound M snr κ =
      (M : ℝ) - 1 -
        (2 / (M : ℝ)) * ∑ i : Fin M, ∑ j ∈ Finset.Ioi i,
          stdNormalCDF (√(snr * (1 - κ i j))) * stdNormalCDF (√(snr * (1 + κ i j))) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_card_real : (∑ i : Fin M, ((Finset.Ioi i).card : ℝ)) * 2 =
      (M : ℝ) * ((M : ℝ) - 1) := by
    have hnat : ((∑ i : Fin M, (Finset.Ioi i).card) * 2 : ℕ) = M * (M - 1) := sum_card_Ioi M
    have hcast :
        (((∑ i : Fin M, (Finset.Ioi i).card) * 2 : ℕ) : ℝ) = ((M * (M - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast [Nat.cast_sub hM] at hcast
    exact hcast
  simp only [symmUnionBound, pairCorrTerm, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  calc
    (2 / (M : ℝ)) *
        ((∑ x : Fin M, ((Finset.Ioi x).card : ℝ)) -
          ∑ x : Fin M, ∑ x_1 ∈ Finset.Ioi x,
            stdNormalCDF (√(snr * (1 - κ x x_1))) * stdNormalCDF (√(snr * (1 + κ x x_1))))
      = (2 / (M : ℝ)) * (∑ x : Fin M, ((Finset.Ioi x).card : ℝ)) -
          (2 / (M : ℝ)) * ∑ x : Fin M, ∑ x_1 ∈ Finset.Ioi x,
            stdNormalCDF (√(snr * (1 - κ x x_1))) * stdNormalCDF (√(snr * (1 + κ x x_1))) := by
      ring
    _ = (M : ℝ) - 1 -
          (2 / (M : ℝ)) * ∑ i : Fin M, ∑ j ∈ Finset.Ioi i,
            stdNormalCDF (√(snr * (1 - κ i j))) * stdNormalCDF (√(snr * (1 + κ i j))) := by
      congr 1
      field_simp [hM0]
      linarith

/-! ### First and second derivatives of $P_{\mathrm{ub}}(\boldsymbol{\kappa})$ at $\mathbf{0}$
(eqs. 78–82) -/

/-- The second-order curvature coefficient $\alpha$ from equation (81):
$\alpha = \frac{1}{M}\sqrt{\gamma}\left[\sqrt{\gamma}\,f^2(\sqrt{\gamma}) +
f(\sqrt{\gamma})\Phi(\sqrt{\gamma})(\gamma + 1)\right]$ where $\gamma = \mathcal{E}/N_0$. -/
noncomputable def taylorCurvatureAlpha (M : ℕ) (snr : ℝ) : ℝ :=
  (1 / (M : ℝ)) * √snr *
    (√snr * stdNormalPDF (√snr) ^ 2 + stdNormalPDF (√snr) * stdNormalCDF (√snr) * (snr + 1))

lemma taylorCurvatureAlpha_def (M : ℕ) (snr : ℝ) :
    taylorCurvatureAlpha M snr =
      (1 / (M : ℝ)) * √snr *
        (√snr * stdNormalPDF (√snr) ^ 2 +
          stdNormalPDF (√snr) * stdNormalCDF (√snr) * (snr + 1)) := rfl

private lemma hasDerivAt_pairCorrTerm {snr κ : ℝ} (hsnr : 0 < snr)
    (hκ_lo : -1 < κ) (hκ_hi : κ < 1) :
    HasDerivAt (pairCorrTerm snr)
      ((snr / (2 * √(snr * (1 - κ)))) * stdNormalPDF (√(snr * (1 - κ))) *
          stdNormalCDF (√(snr * (1 + κ))) -
        (snr / (2 * √(snr * (1 + κ)))) * stdNormalCDF (√(snr * (1 - κ))) *
          stdNormalPDF (√(snr * (1 + κ)))) κ := by
  have h1m_pos : 0 < snr * (1 - κ) := mul_pos hsnr (by linarith)
  have h1p_pos : 0 < snr * (1 + κ) := mul_pos hsnr (by linarith)
  have hu_lin : HasDerivAt (fun t : ℝ ↦ snr * (1 - t)) (-snr) κ := by
    have : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) κ := (hasDerivAt_id κ).const_sub 1
    simpa using this.const_mul snr
  have hv_lin : HasDerivAt (fun t : ℝ ↦ snr * (1 + t)) snr κ := by
    have : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 κ := (hasDerivAt_id κ).const_add 1
    simpa using this.const_mul snr
  have hu : HasDerivAt (fun t : ℝ ↦ √(snr * (1 - t))) (-snr / (2 * √(snr * (1 - κ)))) κ := by
    convert (Real.hasDerivAt_sqrt h1m_pos.ne').comp κ hu_lin using 1
    · ext t; rfl
    · ring
  have hv : HasDerivAt (fun t : ℝ ↦ √(snr * (1 + t))) (snr / (2 * √(snr * (1 + κ)))) κ := by
    convert (Real.hasDerivAt_sqrt h1p_pos.ne').comp κ hv_lin using 1
    · ext t; rfl
    · ring
  have hΦu := (hasDerivAt_stdNormalCDF (√(snr * (1 - κ)))).comp κ hu
  have hΦv := (hasDerivAt_stdNormalCDF (√(snr * (1 + κ)))).comp κ hv
  have hprod := (hΦu.mul hΦv).const_sub 1
  convert hprod using 1
  · ext t
    simp only [pairCorrTerm, Function.comp_def, Pi.mul_apply]
  · simp only [Function.comp_def]
    ring

/-- The first derivative of each pair term at $\kappa = 0$ vanishes, corresponding to
$\left.\nabla_{\boldsymbol{\kappa}} P_{\mathrm{ub}}(\boldsymbol{\kappa})\right|
_{\boldsymbol{\kappa}=\mathbf{0}} = \mathbf{0}$
in equation (79). -/
theorem hasDerivAt_pairCorrTerm_zero {snr : ℝ} (hsnr : 0 < snr) :
    HasDerivAt (pairCorrTerm snr) 0 0 := by
  have h :=
    hasDerivAt_pairCorrTerm hsnr (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
  convert h using 1
  simp only [sub_zero, add_zero, mul_one]
  ring

/-- Partial derivative of $P_{\mathrm{ub}}(\boldsymbol{\kappa})$ with respect to any entry
$\kappa_{a,b}$ vanishes at $\boldsymbol{\kappa} = \mathbf{0}$ (equation (79)). -/
theorem hasDerivAt_symmUnionBound_coord_zero {M : ℕ} {snr : ℝ} (hsnr : 0 < snr) (a b : Fin M) :
    HasDerivAt
      (fun t : ℝ ↦ symmUnionBound M snr
        (Function.update (0 : Fin M → Fin M → ℝ) a (Function.update (0 : Fin M → ℝ) b t)))
      0 0 := by
  by_cases hab : a < b
  · have h_eq :
        (fun t : ℝ ↦ symmUnionBound M snr
          (Function.update (0 : Fin M → Fin M → ℝ) a (Function.update (0 : Fin M → ℝ) b t))) =
        fun t : ℝ ↦ (2 / (M : ℝ)) * pairCorrTerm snr t +
          (2 / (M : ℝ)) *
            (((∑ i : Fin M, (Finset.Ioi i).card : ℕ) : ℝ) - 1) * pairCorrTerm snr 0 := by
      ext t
      simp only [symmUnionBound]
      have h_inner : ∀ i : Fin M,
          ∑ j ∈ Finset.Ioi i,
            pairCorrTerm snr
              (Function.update (0 : Fin M → Fin M → ℝ) a
                (Function.update (0 : Fin M → ℝ) b t) i j) =
          (if i = a then
            pairCorrTerm snr t + (((Finset.Ioi a).card - 1 : ℕ) : ℝ) * pairCorrTerm snr 0
           else ((Finset.Ioi i).card : ℝ) * pairCorrTerm snr 0) := by
        intro i
        by_cases hia : i = a
        · subst hia
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hab)]
          simp only [Function.update_self]
          congr 1
          have h_rest : ∀ j ∈ (Finset.Ioi i).erase b,
              pairCorrTerm snr (Function.update (0 : Fin M → ℝ) b t j) = pairCorrTerm snr 0 := by
            intro j hj
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [Finset.sum_congr rfl h_rest, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_Ioi.mpr hab), nsmul_eq_mul]
        · simp only [hia, ↓reduceIte]
          have h_all : ∀ j ∈ Finset.Ioi i,
              pairCorrTerm snr
                (Function.update (0 : Fin M → Fin M → ℝ) a
                  (Function.update (0 : Fin M → ℝ) b t) i j) =
              pairCorrTerm snr 0 := by
            intro j _
            simp [Function.update_of_ne hia]
          rw [Finset.sum_congr rfl h_all, Finset.sum_const, nsmul_eq_mul]
      simp_rw [h_inner]
      rw [Finset.sum_ite]
      simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
      have h_card_pos : 1 ≤ (Finset.Ioi a).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_Ioi.mpr hab⟩
      have h_rest_cards : ∑ x ∈ Finset.univ.filter (fun x : Fin M ↦ ¬x = a),
          ((Finset.Ioi x).card : ℝ) =
          ((∑ x : Fin M, (Finset.Ioi x).card : ℕ) : ℝ) - ((Finset.Ioi a).card : ℝ) := by
        have h_split := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : Fin M ↦ x = a) (fun x : Fin M ↦ ((Finset.Ioi x).card : ℝ))
        simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton] at h_split
        push_cast
        linarith
      rw [← Finset.sum_mul, h_rest_cards, Nat.cast_sub h_card_pos]
      push_cast
      ring
    rw [h_eq]
    have hc := ((hasDerivAt_pairCorrTerm_zero hsnr).const_mul (2 / (M : ℝ))).add_const
      ((2 / (M : ℝ)) * (((∑ i : Fin M, (Finset.Ioi i).card : ℕ) : ℝ) - 1) * pairCorrTerm snr 0)
    simpa using hc
  · have h_const :
        (fun t : ℝ ↦ symmUnionBound M snr
          (Function.update (0 : Fin M → Fin M → ℝ) a (Function.update (0 : Fin M → ℝ) b t))) =
        fun _ : ℝ ↦ symmUnionBound M snr 0 := by
      ext t
      simp only [symmUnionBound]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hia : i = a
      · subst hia
        have hjb : j ≠ b := fun hjb' ↦ hab (hjb' ▸ Finset.mem_Ioi.mp hj)
        simp [Function.update_of_ne hjb]
      · simp [Function.update_of_ne hia]
    rw [h_const]
    exact hasDerivAt_const 0 _

private lemma hasDerivAt_half_snr_div_sqrt_mul_pdf_mul_cdf {snr : ℝ} (hsnr : 0 < snr) :
    HasDerivAt
      (fun κ : ℝ ↦ (snr / (2 * √(snr * (1 - κ)))) * stdNormalPDF (√(snr * (1 - κ))) *
        stdNormalCDF (√(snr * (1 + κ))))
      ((1 / 4) * √snr *
        (√snr * stdNormalPDF (√snr) ^ 2 +
          stdNormalPDF (√snr) * stdNormalCDF (√snr) * (snr + 1))) 0 := by
  have hsqrt_pos : 0 < √snr := Real.sqrt_pos.mpr hsnr
  have h1m_lin : HasDerivAt (fun t : ℝ ↦ snr * (1 - t)) (-snr) 0 := by
    have : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := (hasDerivAt_id 0).const_sub 1
    simpa using this.const_mul snr
  have h1p_lin : HasDerivAt (fun t : ℝ ↦ snr * (1 + t)) snr 0 := by
    have : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id 0).const_add 1
    simpa using this.const_mul snr
  have hu : HasDerivAt (fun t : ℝ ↦ √(snr * (1 - t))) (-snr / (2 * √snr)) 0 := by
    convert (Real.hasDerivAt_sqrt (by positivity : snr * (1 - 0) ≠ 0)).comp 0 h1m_lin using 1
    · ext t; rfl
    · simp only [sub_zero, mul_one]; ring
  have hv : HasDerivAt (fun t : ℝ ↦ √(snr * (1 + t))) (snr / (2 * √snr)) 0 := by
    convert (Real.hasDerivAt_sqrt (by positivity : snr * (1 + 0) ≠ 0)).comp 0 h1p_lin using 1
    · ext t; rfl
    · simp only [add_zero, mul_one]; ring
  have hinv_u := hu.inv (by simpa [sub_zero, mul_one] using hsqrt_pos.ne')
  have hf_u := (hasDerivAt_stdNormalPDF (√(snr * (1 - 0)))).comp 0 hu
  have hΦ_v := (hasDerivAt_stdNormalCDF (√(snr * (1 + 0)))).comp 0 hv
  have h_scaled := ((hinv_u.mul hf_u).mul hΦ_v).const_mul (snr / 2)
  convert h_scaled using 1
  · ext t
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply]
    ring
  · simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, sub_zero, add_zero, mul_one]
    have hsq : √snr ^ 2 = snr := Real.sq_sqrt hsnr.le
    have h4 : √snr ^ 4 = snr ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
    field_simp [hsqrt_pos.ne']
    rw [h4, hsq]
    ring

private lemma hasDerivAt_half_snr_div_sqrt_cdf_mul_pdf {snr : ℝ} (hsnr : 0 < snr) :
    HasDerivAt
      (fun κ : ℝ ↦ (snr / (2 * √(snr * (1 + κ)))) * stdNormalCDF (√(snr * (1 - κ))) *
        stdNormalPDF (√(snr * (1 + κ))))
      (-(1 / 4) * √snr *
        (√snr * stdNormalPDF (√snr) ^ 2 +
          stdNormalPDF (√snr) * stdNormalCDF (√snr) * (snr + 1))) 0 := by
  have hsqrt_pos : 0 < √snr := Real.sqrt_pos.mpr hsnr
  have h1m_lin : HasDerivAt (fun t : ℝ ↦ snr * (1 - t)) (-snr) 0 := by
    have : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := (hasDerivAt_id 0).const_sub 1
    simpa using this.const_mul snr
  have h1p_lin : HasDerivAt (fun t : ℝ ↦ snr * (1 + t)) snr 0 := by
    have : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id 0).const_add 1
    simpa using this.const_mul snr
  have hu : HasDerivAt (fun t : ℝ ↦ √(snr * (1 - t))) (-snr / (2 * √snr)) 0 := by
    convert (Real.hasDerivAt_sqrt (by positivity : snr * (1 - 0) ≠ 0)).comp 0 h1m_lin using 1
    · ext t; rfl
    · simp only [sub_zero, mul_one]; ring
  have hv : HasDerivAt (fun t : ℝ ↦ √(snr * (1 + t))) (snr / (2 * √snr)) 0 := by
    convert (Real.hasDerivAt_sqrt (by positivity : snr * (1 + 0) ≠ 0)).comp 0 h1p_lin using 1
    · ext t; rfl
    · simp only [add_zero, mul_one]; ring
  have hinv_v := hv.inv (by simpa [add_zero, mul_one] using hsqrt_pos.ne')
  have hf_u := (hasDerivAt_stdNormalCDF (√(snr * (1 - 0)))).comp 0 hu
  have hf_v := (hasDerivAt_stdNormalPDF (√(snr * (1 + 0)))).comp 0 hv
  have h_scaled := ((hinv_v.mul hf_u).mul hf_v).const_mul (snr / 2)
  convert h_scaled using 1
  · ext t
    simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply]
    ring
  · simp only [Function.comp_def, Pi.mul_apply, Pi.inv_apply, sub_zero, add_zero, mul_one]
    have hsq : √snr ^ 2 = snr := Real.sq_sqrt hsnr.le
    have h4 : √snr ^ 4 = snr ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
    field_simp [hsqrt_pos.ne']
    rw [h4, hsq]
    ring

/-- The second derivative of each pair term at $\kappa = 0$ equals
$\frac{1}{2}\sqrt{\gamma}\left[\sqrt{\gamma}\,f^2(\sqrt{\gamma}) +
f(\sqrt{\gamma})\Phi(\sqrt{\gamma})(\gamma + 1)\right]$, yielding
$\left.\nabla^2_{\boldsymbol{\kappa}} P_{\mathrm{ub}}(\boldsymbol{\kappa})\right|
_{\boldsymbol{\kappa}=\mathbf{0}} = \alpha\mathbf{I}$
in equations (80)–(81). -/
theorem hasDerivAt_deriv_pairCorrTerm_zero {snr : ℝ} (hsnr : 0 < snr) :
    HasDerivAt (deriv (pairCorrTerm snr))
      ((1 / 2) * √snr *
        (√snr * stdNormalPDF (√snr) ^ 2 +
          stdNormalPDF (√snr) * stdNormalCDF (√snr) * (snr + 1))) 0 := by
  let dFormula : ℝ → ℝ := fun κ ↦
    (snr / (2 * √(snr * (1 - κ)))) * stdNormalPDF (√(snr * (1 - κ))) *
      stdNormalCDF (√(snr * (1 + κ))) -
    (snr / (2 * √(snr * (1 + κ)))) * stdNormalCDF (√(snr * (1 - κ))) *
      stdNormalPDF (√(snr * (1 + κ)))
  have hd_eq : deriv (pairCorrTerm snr) =ᶠ[𝓝 0] dFormula := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with
      κ hκ
    exact (hasDerivAt_pairCorrTerm hsnr hκ.1 hκ.2).deriv
  have hd_at : HasDerivAt dFormula
      ((1 / 2) * √snr *
        (√snr * stdNormalPDF (√snr) ^ 2 +
          stdNormalPDF (√snr) * stdNormalCDF (√snr) * (snr + 1))) 0 := by
    convert (hasDerivAt_half_snr_div_sqrt_mul_pdf_mul_cdf hsnr).sub
      (hasDerivAt_half_snr_div_sqrt_cdf_mul_pdf hsnr) using 1
    ring
  exact hd_at.congr_of_eventuallyEq hd_eq

/-- Diagonal second partial derivative
$\frac{\partial^2 P_{\mathrm{ub}}}{\partial \kappa_{a,b}^2}(\mathbf{0}) = \alpha$
for $a < b$ (equations (80)–(81)). -/
theorem deriv_second_symmUnionBound_diag_zero {M : ℕ} (hM : 1 ≤ M) {snr : ℝ} (hsnr : 0 < snr)
    {a b : Fin M} (hab : a < b) :
    deriv (deriv (fun t : ℝ ↦ symmUnionBound M snr
      (Function.update (0 : Fin M → Fin M → ℝ) a (Function.update (0 : Fin M → ℝ) b t)))) 0 =
      taylorCurvatureAlpha M snr := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_eq :
      (fun t : ℝ ↦ symmUnionBound M snr
        (Function.update (0 : Fin M → Fin M → ℝ) a (Function.update (0 : Fin M → ℝ) b t))) =
      fun t : ℝ ↦ (2 / (M : ℝ)) * pairCorrTerm snr t +
        (2 / (M : ℝ)) *
          (((∑ i : Fin M, (Finset.Ioi i).card : ℕ) : ℝ) - 1) * pairCorrTerm snr 0 := by
    ext t
    simp only [symmUnionBound]
    have h_inner : ∀ i : Fin M,
        ∑ j ∈ Finset.Ioi i,
          pairCorrTerm snr
            (Function.update (0 : Fin M → Fin M → ℝ) a
              (Function.update (0 : Fin M → ℝ) b t) i j) =
        (if i = a then
          pairCorrTerm snr t + (((Finset.Ioi a).card - 1 : ℕ) : ℝ) * pairCorrTerm snr 0
         else ((Finset.Ioi i).card : ℝ) * pairCorrTerm snr 0) := by
      intro i
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hab)]
        simp only [Function.update_self]
        congr 1
        have h_rest : ∀ j ∈ (Finset.Ioi i).erase b,
            pairCorrTerm snr (Function.update (0 : Fin M → ℝ) b t j) = pairCorrTerm snr 0 := by
          intro j hj
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.sum_congr rfl h_rest, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_Ioi.mpr hab), nsmul_eq_mul]
      · simp only [hia, ↓reduceIte]
        have h_all : ∀ j ∈ Finset.Ioi i,
            pairCorrTerm snr
              (Function.update (0 : Fin M → Fin M → ℝ) a
                (Function.update (0 : Fin M → ℝ) b t) i j) =
              pairCorrTerm snr 0 := by
          intro j _
          simp [Function.update_of_ne hia]
        rw [Finset.sum_congr rfl h_all, Finset.sum_const, nsmul_eq_mul]
    simp_rw [h_inner]
    rw [Finset.sum_ite]
    simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
    have h_card_pos : 1 ≤ (Finset.Ioi a).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_Ioi.mpr hab⟩
    have h_rest_cards : ∑ x ∈ Finset.univ.filter (fun x : Fin M ↦ ¬x = a),
        ((Finset.Ioi x).card : ℝ) =
        ((∑ x : Fin M, (Finset.Ioi x).card : ℕ) : ℝ) - ((Finset.Ioi a).card : ℝ) := by
      have h_split := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Fin M ↦ x = a) (fun x : Fin M ↦ ((Finset.Ioi x).card : ℝ))
      simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton] at h_split
      push_cast
      linarith
    rw [← Finset.sum_mul, h_rest_cards, Nat.cast_sub h_card_pos]
    push_cast
    ring
  have hd1 :
      deriv (fun t : ℝ ↦ symmUnionBound M snr
        (Function.update (0 : Fin M → Fin M → ℝ) a
          (Function.update (0 : Fin M → ℝ) b t))) =ᶠ[𝓝 0]
      fun t : ℝ ↦ (2 / (M : ℝ)) * deriv (pairCorrTerm snr) t := by
    filter_upwards
      [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [h_eq]
    have hd_t := ((hasDerivAt_pairCorrTerm hsnr ht.1 ht.2).const_mul (2 / (M : ℝ))).add_const
      ((2 / (M : ℝ)) * (((∑ i : Fin M, (Finset.Ioi i).card : ℕ) : ℝ) - 1) * pairCorrTerm snr 0)
    rw [hd_t.deriv, (hasDerivAt_pairCorrTerm hsnr ht.1 ht.2).deriv]
  rw [hd1.deriv_eq,
    (((hasDerivAt_deriv_pairCorrTerm_zero hsnr).const_mul (2 / (M : ℝ))).deriv)]
  simp only [taylorCurvatureAlpha]
  field_simp [hM0]

/-! ### Evaluation at $\boldsymbol{\kappa} = \mathbf{0}$, Mills' ratio bound, and high-SNR limit
(eqs. 83–86) -/

/-- Equation (83): at $\boldsymbol{\kappa} = \mathbf{0}$ (biorthogonal signaling),
$P_{\mathrm{ub}}(\mathbf{0}) = (M - 1)Q(\sqrt{\gamma})[2 - Q(\sqrt{\gamma})]$. -/
theorem symmUnionBound_zero (M : ℕ) (hM : 1 ≤ M) (snr : ℝ) :
    symmUnionBound M snr 0 =
      ((M : ℝ) - 1) * gaussianQ (√snr) * (2 - gaussianQ (√snr)) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_card_real : (∑ i : Fin M, ((Finset.Ioi i).card : ℝ)) * 2 =
      (M : ℝ) * ((M : ℝ) - 1) := by
    have hnat : ((∑ i : Fin M, (Finset.Ioi i).card) * 2 : ℕ) = M * (M - 1) := sum_card_Ioi M
    have hcast :
        (((∑ i : Fin M, (Finset.Ioi i).card) * 2 : ℕ) : ℝ) = ((M * (M - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast [Nat.cast_sub hM] at hcast
    exact hcast
  simp only [symmUnionBound, Pi.zero_apply, Finset.sum_const, nsmul_eq_mul]
  have hterm : pairCorrTerm snr 0 = gaussianQ (√snr) * (2 - gaussianQ (√snr)) := by
    simp only [pairCorrTerm, sub_zero, add_zero, mul_one, stdNormalCDF_def]
    ring
  rw [hterm]
  calc
    (2 / (M : ℝ)) *
        (∑ x : Fin M, ((Finset.Ioi x).card : ℝ) * (gaussianQ (√snr) * (2 - gaussianQ (√snr))))
      = ((2 / (M : ℝ)) * (∑ x : Fin M, ((Finset.Ioi x).card : ℝ))) *
          (gaussianQ (√snr) * (2 - gaussianQ (√snr))) := by
      rw [← Finset.sum_mul]
      ring
    _ = ((M : ℝ) - 1) * gaussianQ (√snr) * (2 - gaussianQ (√snr)) := by
      rw [mul_assoc ((M : ℝ) - 1)]
      congr 1
      have h_mul : 2 * (∑ i : Fin M, ((Finset.Ioi i).card : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) := by
        linarith
      rw [div_mul_eq_mul_div, h_mul, div_eq_mul_inv]
      field_simp [hM0]

/-- Equations (84)–(85): applying the Mills' ratio bound $Q(x) < \frac{1}{x}f(x)$ for $x > 0$
in the moderate-to-high SNR regime where $\frac{1}{\sqrt{\gamma}}f(\sqrt{\gamma}) \le 1$
(in particular for all $\gamma \ge \frac{1}{2}$) yields
$P_{\mathrm{ub}}(\mathbf{0}) < (M - 1)\left[\frac{2}{\sqrt{\gamma}}f(\sqrt{\gamma}) -
\frac{1}{\gamma}f^2(\sqrt{\gamma})\right]$ for $M \ge 2$. -/
theorem symmUnionBound_zero_lt_mills {M : ℕ} (hM : 2 ≤ M) {snr : ℝ} (hsnr : 0 < snr)
    (hu_le : (√snr)⁻¹ * stdNormalPDF (√snr) ≤ 1) :
    symmUnionBound M snr 0 <
      ((M : ℝ) - 1) *
        ((2 / √snr) * stdNormalPDF (√snr) - (1 / snr) * stdNormalPDF (√snr) ^ 2) := by
  have hx_pos : 0 < √snr := Real.sqrt_pos.mpr hsnr
  have hM1_pos : 0 < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  have hQ_lt_mills : gaussianQ (√snr) < (√snr)⁻¹ * stdNormalPDF (√snr) := by
    have hm := millsRatio_lt_inv hx_pos
    rw [millsRatio_def, div_lt_iff₀ (gaussianPDFReal_pos 0 1 (√snr) one_ne_zero)] at hm
    simpa [stdNormalPDF_def, mul_comm] using hm
  have h_quad : gaussianQ (√snr) * (2 - gaussianQ (√snr)) <
      ((√snr)⁻¹ * stdNormalPDF (√snr)) * (2 - (√snr)⁻¹ * stdNormalPDF (√snr)) := by
    set q := gaussianQ (√snr)
    set u := (√snr)⁻¹ * stdNormalPDF (√snr)
    have hq_lt_one : q < 1 := gaussianQ_lt_one (√snr)
    have hdiff : u * (2 - u) - q * (2 - q) = (u - q) * (2 - u - q) := by ring
    have hpos : 0 < (u - q) * (2 - u - q) := mul_pos (by linarith) (by linarith)
    linarith
  rw [symmUnionBound_zero M (by omega) snr, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hM1_pos
  have h_rhs : ((√snr)⁻¹ * stdNormalPDF (√snr)) * (2 - (√snr)⁻¹ * stdNormalPDF (√snr)) =
      (2 / √snr) * stdNormalPDF (√snr) - (1 / snr) * stdNormalPDF (√snr) ^ 2 := by
    have hsq : √snr * √snr = snr := Real.mul_self_sqrt hsnr.le
    field_simp [hx_pos.ne', hsnr.ne']
    calc stdNormalPDF (√snr) * (√snr * 2 - stdNormalPDF (√snr)) * snr
        = √snr * stdNormalPDF (√snr) * (2 * snr - √snr * stdNormalPDF (√snr)) +
            stdNormalPDF (√snr) ^ 2 * (√snr * √snr - snr) := by ring
      _ = √snr * stdNormalPDF (√snr) * (2 * snr - √snr * stdNormalPDF (√snr)) := by
        rw [hsq, sub_self, mul_zero, add_zero]
  linarith

/-- Equation (86) (Appendix A): as the SNR $\gamma = \mathcal{E}/N_0 \to \infty$, the normalized
curvature ratio satisfies
$\lim_{\gamma \to \infty} \frac{\alpha / P_{\mathrm{ub}}(\mathbf{0})}{\gamma^2 / (2M(M - 1))}
= 1$. -/
theorem tendsto_alpha_div_symmUnionBound_zero {M : ℕ} (hM : 2 ≤ M) :
    Tendsto
      (fun snr : ℝ ↦
        (taylorCurvatureAlpha M snr / symmUnionBound M snr 0) /
          (snr ^ 2 / (2 * (M : ℝ) * ((M : ℝ) - 1))))
      atTop (𝓝 1) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1 : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  let numFn : ℝ → ℝ := fun x ↦
    2 * (stdNormalPDF x / x + stdNormalCDF x * (1 + x ^ (-2 : ℤ)))
  let denFn : ℝ → ℝ := fun x ↦
    (x * millsRatio x) * (2 - gaussianQ x)
  have h_pdf_atTop : Tendsto stdNormalPDF atTop (𝓝 0) := by
    have h_exp : Tendsto (fun x : ℝ ↦ rexp (-x ^ 2 / 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h_sq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have h_div : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atTop atTop :=
        Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) h_sq
      have h_neg := tendsto_neg_atTop_atBot.comp h_div
      simpa [Function.comp_def, neg_div] using h_neg
    have h_mul := h_exp.const_mul (√(2 * π))⁻¹
    have h_eq : stdNormalPDF = fun x : ℝ ↦ (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) :=
      funext stdNormalPDF_eq
    rw [h_eq]
    simpa using h_mul
  have h_pdf_div : Tendsto (fun x : ℝ ↦ stdNormalPDF x / x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h_pdf_atTop.mul tendsto_inv_atTop_zero
  have h_cdf_atTop : Tendsto stdNormalCDF atTop (𝓝 1) := by
    have h_eq : stdNormalCDF = fun x : ℝ ↦ 1 - gaussianQ x := funext stdNormalCDF_def
    rw [h_eq]
    simpa using tendsto_const_nhds.sub tendsto_gaussianQ_atTop
  have h_one_plus_inv : Tendsto (fun x : ℝ ↦ 1 + x ^ (-2 : ℤ)) atTop (𝓝 1) := by
    have h_inv_sq : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [zpow_neg, zpow_ofNat] using tendsto_const_nhds.add h_inv_sq
  have h_num : Tendsto numFn atTop (𝓝 2) := by
    have h_sum := h_pdf_div.add (h_cdf_atTop.mul h_one_plus_inv)
    simpa [numFn] using h_sum.const_mul 2
  have h_den : Tendsto denFn atTop (𝓝 2) := by
    have h_two_sub : Tendsto (fun x : ℝ ↦ 2 - gaussianQ x) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub tendsto_gaussianQ_atTop
    simpa [denFn] using tendsto_mul_millsRatio_atTop.mul h_two_sub
  have h_quot : Tendsto (fun x : ℝ ↦ numFn x / denFn x) atTop (𝓝 1) := by
    convert h_num.div h_den (by norm_num) using 1
    norm_num
  have h_sqrt : Tendsto Real.sqrt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨max b 0 ^ 2, fun x hx ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩
  have h_comp : Tendsto (fun snr : ℝ ↦ numFn (√snr) / denFn (√snr)) atTop (𝓝 1) :=
    h_quot.comp h_sqrt
  refine h_comp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  have hx_pos : 0 < √snr := Real.sqrt_pos.mpr hsnr
  have hx_ne : √snr ≠ 0 := hx_pos.ne'
  have hsq : √snr ^ 2 = snr := Real.sq_sqrt hsnr.le
  have h4 : √snr ^ 4 = snr ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  have hpdf_ne : stdNormalPDF (√snr) ≠ 0 := (stdNormalPDF_pos (√snr)).ne'
  have hQ_ne : gaussianQ (√snr) ≠ 0 := (gaussianQ_pos (√snr)).ne'
  have h2Q_ne : 2 - gaussianQ (√snr) ≠ 0 := by linarith [gaussianQ_lt_one (√snr)]
  have hmills : millsRatio (√snr) = gaussianQ (√snr) / stdNormalPDF (√snr) := by
    simp [millsRatio_def, stdNormalPDF_def]
  rw [symmUnionBound_zero M (by omega) snr]
  simp only [numFn, denFn, taylorCurvatureAlpha, hmills, zpow_neg, zpow_ofNat]
  field_simp [hM0, hM1, hx_ne, hsnr.ne', hpdf_ne, hQ_ne, h2Q_ne]
  rw [h4, hsq]
  ring

end Papers.arxiv_2503_07765
