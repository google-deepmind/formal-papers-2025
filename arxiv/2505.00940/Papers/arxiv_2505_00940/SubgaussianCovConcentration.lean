module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00940.OperatorNorms
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Sub-Gaussian Feature Sampling and Empirical Covariance Concentration

Formalizes the $1/4$-net operator-norm bound and uniform empirical covariance / objective-value
concentration (`\label{lemma: obj val diff}`) from Section 4 and Appendix B.3, C.5 of Wang,
Liu, Lei, Bach, and Guo (`arXiv:2505.00940v3`) on top of `SubgaussianSourceSamples` (`Defs.lean`).

## Main declarations

- `Papers.«arxiv-2505.00940».abs_dotProduct_mulVec_le_spectralNorm_mul`
- `Papers.«arxiv-2505.00940».spectralNorm_le_two_mul_of_isCover_sphere`
- `Papers.«arxiv-2505.00940».exists_const_subgaussian_cov_opNorm_concentration`
- `Papers.«arxiv-2505.00940».maxSourceOpNorm_le_of_forall_abs_sub_le`
- `Papers.«arxiv-2505.00940».abs_traceInner_weightedCov_sub_le_of_forall_opNorm_le`
- `Papers.«arxiv-2505.00940».abs_worstCaseExplainedVar_sub_le_of_forall_opNorm_le`
- `Papers.«arxiv-2505.00940».exists_const_subgaussian_obj_val_diff`

## Source correspondence

- `main.tex` (`arXiv:2505.00940v3`):
  - Section 4, `\label{cond: subgauss}` (lines 725–733): `SubgaussianSourceSamples`.
  - Section 4 / Appendix B.3, C.5, `\label{lemma: obj val diff}` (lines 2015–2025, 3132–3158)
    and `\label{eq: element wise diff}` (2029): `exists_const_subgaussian_cov_opNorm_concentration`,
    `exists_const_subgaussian_obj_val_diff`.

## Formalization notes

In `arXiv:2505.00940v3` (`main.tex:730`), Condition 1 normalizes $\|\langle X_i^{(l)}, u
\rangle\|_{\psi_2}$ by $\|\Sigma^{(l)}\|_{\mathrm{op}}$ instead of
$\|\Sigma^{(l)}\|_{\mathrm{op}}^{1/2}$ (so the $\psi_2$ norm scales as
$\sigma \|\Sigma^{(l)}\|_{\mathrm{op}}^{1/2}$, matching `main.tex:2019, 2022, 3136, 3152`), and
`main.tex:2029, 2037` omit $\sigma^2$. Both are resolved in `SubgaussianSourceSamples` (`Defs.lean`)
and `exists_const_subgaussian_obj_val_diff`.
-/

public section

namespace Papers.arxiv_2505_00940

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Quadratic-Form `1/4`-Net Operator-Norm Bound -/

section SphereNetBound

/-- For any `B : Matrix (Fin d) (Fin d) ℝ` and `a b : EuclideanSpace ℝ (Fin d)`,
`|aᵀ B b| ≤ Matrix.spectralNorm B * ‖a‖ * ‖b‖`. -/
theorem abs_dotProduct_mulVec_le_spectralNorm_mul {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (a b : EuclideanSpace ℝ (Fin d)) :
    |dotProduct a.ofLp (B *ᵥ b.ofLp)| ≤ Matrix.spectralNorm B * ‖a‖ * ‖b‖ := by
  have hinner : dotProduct a.ofLp (B *ᵥ b.ofLp) = ⟪a, B.toEuclideanLin b⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]; ring
  have hnorm : ‖B.toEuclideanLin b‖ ≤ Matrix.spectralNorm B * ‖b‖ :=
    Matrix.norm_toEuclideanLin_le_spectralNorm B b
  rw [hinner, ← Real.norm_eq_abs]
  calc ‖⟪a, B.toEuclideanLin b⟫_ℝ‖
    _ ≤ ‖a‖ * ‖B.toEuclideanLin b‖ := norm_inner_le_norm a (B.toEuclideanLin b)
    _ ≤ ‖a‖ * (Matrix.spectralNorm B * ‖b‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg a)
    _ = Matrix.spectralNorm B * ‖a‖ * ‖b‖ := by ring

private lemma isSymm_spectralNorm_le_of_forall_unit_abs_dotProduct {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → |dotProduct u.ofLp (B *ᵥ u.ofLp)| ≤ c) :
    Matrix.spectralNorm B ≤ c := by
  have hBh : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.spectralNorm_eq_l2OpNorm, hBh.l2_opNorm_eq_norm_eigenvalues,
    pi_norm_le_iff_of_nonneg hc]
  intro i; let u : EuclideanSpace ℝ (Fin d) := hBh.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hBh.eigenvectorBasis.norm_eq_one i
  have hdot1 : dotProduct u.ofLp u.ofLp = 1 := by
    rw [← show ‖u‖ ^ 2 = dotProduct u.ofLp u.ofLp by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
      hu_norm, one_pow]
  have heig : dotProduct u.ofLp (B *ᵥ u.ofLp) = hBh.eigenvalues i := by
    rw [show B *ᵥ u.ofLp = hBh.eigenvalues i • u.ofLp from by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hBh.mulVec_eigenvectorBasis i,
      dotProduct_smul, smul_eq_mul, hdot1, mul_one]
  simpa only [Real.norm_eq_abs, ← heig] using h u hu_norm

/-- Quadratic-form `1/4`-net inequality: if `B` is symmetric, `N` is a `1/4`-cover of the unit
sphere in `EuclideanSpace ℝ (Fin d)` contained in the unit sphere, and `|uᵀ B u| ≤ R` on `N` with
`0 ≤ R`, then `Matrix.spectralNorm B ≤ 2 * R`. -/
theorem spectralNorm_le_two_mul_of_isCover_sphere {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) {N : Finset (EuclideanSpace ℝ (Fin d))}
    (hN_sub : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1)
    (hN_cov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) N)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ u ∈ N, |dotProduct u.ofLp (B *ᵥ u.ofLp)| ≤ R) :
    Matrix.spectralNorm B ≤ 2 * R := by
  have hhalf : Matrix.spectralNorm B ≤ R + (1 / 2 : ℝ) * Matrix.spectralNorm B := by
    refine isSymm_spectralNorm_le_of_forall_unit_abs_dotProduct hB
      (add_nonneg hR (mul_nonneg (by norm_num) (Matrix.spectralNorm_nonneg B))) fun w hw ↦ ?_
    have hw_cov := Metric.isCover_iff_subset_iUnion_closedBall.mp hN_cov
      (mem_sphere_zero_iff_norm.mpr hw)
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop, Metric.mem_closedBall,
      dist_eq_norm] at hw_cov
    obtain ⟨u, huN, hwu⟩ := hw_cov
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub huN)
    have hwu_real : ‖w - u‖ ≤ 1 / 4 := by
      simpa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hwu
    have hsplit : dotProduct w.ofLp (B *ᵥ w.ofLp) = dotProduct u.ofLp (B *ᵥ u.ofLp) +
        dotProduct (w - u).ofLp (B *ᵥ w.ofLp) + dotProduct u.ofLp (B *ᵥ (w - u).ofLp) := by
      have hwu_ofLp : (w - u).ofLp = w.ofLp - u.ofLp := rfl
      rw [hwu_ofLp, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]; ring
    rw [hsplit]
    have h1 := hbound u huN
    have h2 : |dotProduct (w - u).ofLp (B *ᵥ w.ofLp)| ≤ (1 / 4 : ℝ) * Matrix.spectralNorm B :=
      (abs_dotProduct_mulVec_le_spectralNorm_mul B _ _).trans <| by
        rw [hw, mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right hwu_real
          (Matrix.spectralNorm_nonneg B)
    have h3 : |dotProduct u.ofLp (B *ᵥ (w - u).ofLp)| ≤ (1 / 4 : ℝ) * Matrix.spectralNorm B :=
      (abs_dotProduct_mulVec_le_spectralNorm_mul B _ _).trans <| by
        rw [hu_norm, mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right hwu_real
          (Matrix.spectralNorm_nonneg B)
    linarith [abs_add_le (dotProduct u.ofLp (B *ᵥ u.ofLp) + dotProduct (w - u).ofLp (B *ᵥ w.ofLp))
        (dotProduct u.ofLp (B *ᵥ (w - u).ofLp)),
      abs_add_le (dotProduct u.ofLp (B *ᵥ u.ofLp)) (dotProduct (w - u).ofLp (B *ᵥ w.ofLp))]
  linarith

end SphereNetBound

/-! ### 2. Orlicz `ψ₁` Concentration and Repaired Lemma (`\label{lemma: obj val diff}`) -/

section SubgaussianConcentration

private lemma dotProduct_empiricalCov_sub_mulVec {Ω : Type*} {m d : ℕ} (hm : 0 < m)
    (Y : Fin m → Ω → Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (ω : Ω) (u : Fin d → ℝ) :
    dotProduct u ((empiricalCov Y ω - S) *ᵥ u) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ((dotProduct (Y i ω) u) ^ 2 - dotProduct u (S *ᵥ u)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_empiricalCov_mulVec, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (sq (dotProduct (Y i ω) u)).symm

private lemma measurable_abs_quadForm_empiricalSourceCov_sub {Ω : Type*} [MeasurableSpace Ω]
    {L d : ℕ} {n : Fin L → ℕ} {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
    (hX : ∀ l i, Measurable (X l i)) (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (l : Fin L) (u : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ω ↦ |dotProduct u.ofLp ((empiricalSourceCov X ω l - Sigma l) *ᵥ u.ofLp)|) := by
  have hinner : ∀ i, Measurable (fun ω ↦ dotProduct (X l i ω) u.ofLp) := fun i ↦ by
    simp only [dotProduct]; exact Finset.measurable_sum Finset.univ fun a _ ↦
      ((measurable_pi_apply a).comp (hX l i)).mul_const (u.ofLp a)
  have hquad : Measurable (fun ω ↦ dotProduct u.ofLp (empiricalSourceCov X ω l *ᵥ u.ofLp)) := by
    simp_rw [empiricalSourceCov_def, dotProduct_empiricalCov_mulVec]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ (hinner i).mul (hinner i)).const_mul _
  simp_rw [Matrix.sub_mulVec, dotProduct_sub]
  exact continuous_abs.measurable.comp (hquad.sub_const _)

private lemma log_nine_le_three : Real.log 9 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
  have hsum : (∑ i ∈ Finset.range 4, (3 : ℝ) ^ i / (i.factorial : ℝ)) = 13 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma add_one_pow_div_factorial_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (a + 1) ^ n / (n.factorial : ℝ) ≤ 2 ^ n * (Real.exp a + 1) := by
  have hpow_max : (max a 1) ^ n ≤ a ^ n + 1 := by
    rcases le_total a 1 with h1 | h1
    · rw [max_eq_right h1, one_pow]; linarith [pow_nonneg ha n]
    · rw [max_eq_left h1]; linarith
  have hpow : (a + 1) ^ n ≤ 2 ^ n * (a ^ n + 1) := by
    rw [show a + 1 = 2 * ((a + 1) / 2) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith)
      (by linarith [le_max_left a 1, le_max_right a 1]) n).trans hpow_max) (by positivity)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1_fac : (1 : ℝ) / (n.factorial : ℝ) ≤ 1 :=
    (div_le_one hfac_pos).mpr (by exact_mod_cast Nat.factorial_pos n)
  calc (a + 1) ^ n / (n.factorial : ℝ)
    _ ≤ (2 ^ n * (a ^ n + 1)) / (n.factorial : ℝ) := div_le_div_of_nonneg_right hpow hfac_pos.le
    _ = 2 ^ n * (a ^ n / (n.factorial : ℝ) + 1 / (n.factorial : ℝ)) := by ring
    _ ≤ 2 ^ n * (Real.exp a + 1) := mul_le_mul_of_nonneg_left
      (add_le_add (Real.pow_div_factorial_le_exp a ha n) h1_fac) (by positivity)

private lemma integrable_exp_mul_and_mgf_le_of_psi2 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZm : Measurable Z)
    {K c s : ℝ} (hK : 0 < K) (hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hexp_int : Integrable (fun ω ↦ Real.exp ((Z ω / K) ^ 2)) μ)
    (hexp_le : ∫ ω, Real.exp ((Z ω / K) ^ 2) ∂μ ≤ 2)
    (hZ_sq : ∫ ω, Z ω ^ 2 ∂μ = c) (hc_le : c ≤ K ^ 2) (hs : |s| ≤ 1 / (4 * K ^ 2)) :
    let Y : Ω → ℝ := fun ω ↦ Z ω ^ 2 - c
    Integrable (fun ω ↦ Real.exp (s * Y ω)) μ ∧
      ProbabilityTheory.mgf Y μ s ≤ Real.exp (24 * K ^ 4 * s ^ 2) := by
  intro Y
  have hc0 : 0 ≤ c := by rw [← hZ_sq]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hY_meas : Measurable Y := (hZm.pow_const 2).sub_const c
  have hY_abs : ∀ ω, |Y ω| ≤ K ^ 2 * ((Z ω / K) ^ 2 + 1) := fun ω ↦ by
    dsimp only [Y]; rw [show Z ω ^ 2 = K ^ 2 * (Z ω / K) ^ 2 by field_simp [hK.ne'], abs_sub_le_iff]
    have hnn : 0 ≤ K ^ 2 * (Z ω / K) ^ 2 := by positivity
    constructor <;> linarith
  have hint_mgf : Integrable (fun ω ↦ Real.exp (s * Y ω)) μ := by
    refine (hexp_int.const_mul (Real.exp (1 / 4))).mono'
      ((hY_meas.const_mul s).exp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 : s * Y ω ≤ |s| * |Y ω| := (le_abs_self (s * Y ω)).trans_eq (abs_mul s (Y ω))
    have h2 := mul_le_mul hs (hY_abs ω) (abs_nonneg _) (by positivity)
    have h3 : (1 / (4 * K ^ 2)) * (K ^ 2 * ((Z ω / K) ^ 2 + 1)) =
        ((Z ω / K) ^ 2 + 1) / 4 := by field_simp [hK.ne']
    linarith [sq_nonneg (Z ω / K)]
  refine ⟨hint_mgf, ?_⟩
  let G : Ω → ℝ := fun ω ↦ Real.exp ((Z ω / K) ^ 2) + 1
  have hG_int : Integrable G μ := hexp_int.add (integrable_const 1)
  have hG_le : ∫ ω, G ω ∂μ ≤ 3 := by
    dsimp only [G]; rw [integral_add hexp_int (integrable_const 1), integral_const,
      probReal_univ, smul_eq_mul, mul_one]; linarith
  let r : ℝ := |s| * 2 * K ^ 2
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_le_half : r ≤ 1 / 2 := by
    calc |s| * 2 * K ^ 2 ≤ (1 / (4 * K ^ 2)) * 2 * K ^ 2 := by gcongr
      _ = 1 / 2 := by field_simp [hK.ne']; norm_num
  have hr_lt_one : r < 1 := hr_le_half.trans_lt (by norm_num)
  let f : ℕ → Ω → ℝ := fun n ω ↦ (s * Y ω) ^ n / (n.factorial : ℝ)
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) μ :=
    fun n ↦ (((hY_meas.const_mul s).pow_const n).div_const _).aestronglyMeasurable
  have hf_norm_le : ∀ n : ℕ, ∀ ω : Ω, ‖f n ω‖ ≤ r ^ n * G ω := fun n ω ↦ by
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [Real.norm_eq_abs]; dsimp only [f]; rw [abs_div, abs_pow, abs_of_pos hfac_pos, abs_mul]
    calc (|s| * |Y ω|) ^ n / (n.factorial : ℝ)
      _ ≤ (|s| * (K ^ 2 * ((Z ω / K) ^ 2 + 1))) ^ n / (n.factorial : ℝ) := by
        gcongr; exact hY_abs ω
      _ = (|s| * K ^ 2) ^ n * (((Z ω / K) ^ 2 + 1) ^ n / (n.factorial : ℝ)) := by
        rw [← mul_assoc, mul_pow, mul_div_assoc]
      _ ≤ (|s| * K ^ 2) ^ n * (2 ^ n * G ω) := by
        gcongr; exact add_one_pow_div_factorial_le (sq_nonneg _) n
      _ = r ^ n * G ω := by
        dsimp only [r]; rw [← mul_assoc, ← mul_pow, show |s| * K ^ 2 * 2 = |s| * 2 * K ^ 2 by ring]
  have hint_norm : ∀ n : ℕ, Integrable (fun ω ↦ ‖f n ω‖) μ := fun n ↦
    (hG_int.const_mul (r ^ n)).mono' (hf_meas n).norm (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hf_norm_le n ω)
  have hf_int_le : ∀ n : ℕ, ∫ ω, ‖f n ω‖ ∂μ ≤ 3 * r ^ n := fun n ↦
    (integral_mono (hint_norm n) (hG_int.const_mul _) (hf_norm_le n)).trans <| by
      rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left hG_le (pow_nonneg hr_nn n)).trans_eq
        (by ring)
  have hsum3 : Summable (fun n : ℕ ↦ 3 * r ^ n) :=
    (hasSum_geometric_of_lt_one hr_nn hr_lt_one).summable.mul_left 3
  have hf_lint_ne_top : (∑' n : ℕ, ∫⁻ ω, ‖f n ω‖ₑ ∂μ) ≠ ⊤ := by
    have hf_lint_le : ∀ n : ℕ, ∫⁻ ω, ‖f n ω‖ₑ ∂μ ≤ ENNReal.ofReal (3 * r ^ n) := fun n ↦ by
      rw [show (fun ω ↦ ‖f n ω‖ₑ) = fun ω ↦ ENNReal.ofReal ‖f n ω‖ from
          funext fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs],
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint_norm n)
          (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hf_int_le n)
    exact ne_of_lt <| (tsum_le_tsum hf_lint_le).trans_lt <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum3]
      exact ENNReal.ofReal_lt_top
  have h_int_tsum : ∫ ω, Real.exp (s * Y ω) ∂μ = ∑' n : ℕ, ∫ ω, f n ω ∂μ := by
    rw [show (fun ω ↦ Real.exp (s * Y ω)) = fun ω ↦ ∑' n : ℕ, f n ω from
      funext fun ω ↦ by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
    exact MeasureTheory.integral_tsum hf_meas hf_lint_ne_top
  have hsum_int : Summable (fun n : ℕ ↦ ∫ ω, f n ω ∂μ) := Summable.of_norm_bounded hsum3 fun n ↦
    (MeasureTheory.norm_integral_le_integral_norm (f n)).trans (hf_int_le n)
  have h0 : ∫ ω, f 0 ω ∂μ = 1 := by
    rw [show f 0 = fun _ ↦ (1 : ℝ) from funext fun ω ↦ by simp [f],
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  have h1 : ∫ ω, f 1 ω ∂μ = 0 := by
    have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
      dsimp only [Y]; rw [integral_sub hZ_sq_int (integrable_const c), hZ_sq, integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self]
    rw [show f 1 = fun ω ↦ s * Y ω from funext fun ω ↦ by simp [f],
      integral_const_mul, hY_mean, mul_zero]
  have htail_le : ∑' k : ℕ, ∫ ω, f (k + 2) ω ∂μ ≤ 24 * K ^ 4 * s ^ 2 := by
    have hpt : ∀ k : ℕ, ∫ ω, f (k + 2) ω ∂μ ≤ 3 * r ^ (k + 2) := fun k ↦ by
      have hnorm : |∫ ω, f (k + 2) ω ∂μ| ≤ ∫ ω, ‖f (k + 2) ω‖ ∂μ := by
        simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (f (k + 2))
      exact (le_abs_self _).trans (hnorm.trans (hf_int_le (k + 2)))
    calc ∑' k : ℕ, ∫ ω, f (k + 2) ω ∂μ
      _ ≤ ∑' k : ℕ, 3 * r ^ (k + 2) := Summable.tsum_le_tsum hpt
        ((summable_nat_add_iff 2).mpr hsum_int) ((summable_nat_add_iff 2).mpr hsum3)
      _ = (3 * r ^ 2) * ∑' k : ℕ, r ^ k := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_add]; ring
      _ = 3 * r ^ 2 * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr_nn hr_lt_one]
      _ ≤ 3 * r ^ 2 * 2 := mul_le_mul_of_nonneg_left
        ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)) (by positivity)
      _ = 24 * K ^ 4 * s ^ 2 := by dsimp only [r]; rw [mul_pow, mul_pow, sq_abs]; ring
  have hmgf_le : ProbabilityTheory.mgf Y μ s ≤ 1 + 24 * K ^ 4 * s ^ 2 := by
    rw [ProbabilityTheory.mgf, h_int_tsum, ← hsum_int.sum_add_tsum_nat_add 2,
      Finset.sum_range_succ, Finset.sum_range_one, h0, h1, add_zero]; linarith
  exact hmgf_le.trans (by linarith [Real.add_one_le_exp (24 * K ^ 4 * s ^ 2)])

private lemma measureReal_abs_quadForm_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m d : ℕ} (hm : 0 < m)
    {Y : Fin m → Ω → Fin d → ℝ} {S : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hS_pos : 0 < Matrix.spectralNorm S)
    (hS_le : Matrix.spectralNorm S ≤ σ ^ 2 * Matrix.spectralNorm S)
    (hY_meas : ∀ i : Fin m, Measurable (Y i))
    (hY_indep : ProbabilityTheory.iIndepFun Y μ) (u : Fin d → ℝ)
    (hpsi2 : ∀ i : Fin m, MemSubgaussianPsi2 (fun ω ↦ dotProduct (Y i ω) u) μ ∧
      subgaussianPsi2Norm (fun ω ↦ dotProduct (Y i ω) u) μ ≤ σ * Real.sqrt (Matrix.spectralNorm S))
    (hsec : ∀ i : Fin m, ∫ ω, (dotProduct (Y i ω) u) ^ 2 ∂μ = dotProduct u (S *ᵥ u))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 96 * σ ^ 2 * Matrix.spectralNorm S *
        (Real.sqrt (((d : ℝ) + t) / (m : ℝ)) + ((d : ℝ) + t) / (m : ℝ)) <
        |dotProduct u ((empiricalCov Y ω - S) *ᵥ u)|} ≤
      2 * ((9 : ℝ) ^ d)⁻¹ * Real.exp (-t) := by
  have hσ_pos : 0 < σ := by
    rcases hσ.eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero, zero_mul] at hS_le; linarith
    · exact hpos
  let K : ℝ := 2 * (σ * Real.sqrt (Matrix.spectralNorm S))
  have hK_pos : 0 < K := mul_pos two_pos (mul_pos hσ_pos (Real.sqrt_pos.mpr hS_pos))
  have hK_sq : K ^ 2 = 4 * σ ^ 2 * Matrix.spectralNorm S := by
    dsimp only [K]; rw [mul_pow, mul_pow, Real.sq_sqrt hS_pos.le]; ring
  let a : ℝ := ((d : ℝ) + t) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  let ε : ℝ := 24 * K ^ 2 * (Real.sqrt a + a)
  have hε_eq : ε = 96 * σ ^ 2 * Matrix.spectralNorm S * (Real.sqrt a + a) := by
    dsimp only [ε]; rw [hK_sq]; ring
  let s : ℝ := min (ε / (48 * K ^ 4)) (1 / (4 * K ^ 2))
  have hs_nn : 0 ≤ s := le_min (by dsimp only [ε]; positivity) (by positivity)
  have hs_abs : |s| ≤ 1 / (4 * K ^ 2) := by rw [abs_of_nonneg hs_nn]; exact min_le_right _ _
  have hms_abs : |-s| ≤ 1 / (4 * K ^ 2) := by rwa [abs_neg]
  let g : (Fin d → ℝ) → ℝ := fun v ↦ (dotProduct v u) ^ 2 - dotProduct u (S *ᵥ u)
  have hg_meas : Measurable g := by dsimp only [g, dotProduct]; fun_prop
  have hW_indep : ProbabilityTheory.iIndepFun (fun i ↦ g ∘ Y i) μ :=
    hY_indep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hW_meas : ∀ i : Fin m, Measurable (fun ω ↦ (g ∘ Y i) ω) := fun i ↦ hg_meas.comp (hY_meas i)
  have hquad_le : dotProduct u (S *ᵥ u) ≤ K ^ 2 := by
    have hsq := (hpsi2 ⟨0, hm⟩).1.integral_sq_le (hpsi2 ⟨0, hm⟩).2
    rw [hsec ⟨0, hm⟩] at hsq
    refine hsq.trans ?_; rw [mul_pow, Real.sq_sqrt hS_pos.le, hK_sq]
    linarith [mul_nonneg (sq_nonneg σ) hS_pos.le]
  have hW_mgf : ∀ r : ℝ, |r| ≤ 1 / (4 * K ^ 2) → ∀ i : Fin m,
      Integrable (fun ω ↦ Real.exp (r * (g ∘ Y i) ω)) μ ∧
        ProbabilityTheory.mgf (g ∘ Y i) μ r ≤ Real.exp (24 * K ^ 4 * r ^ 2) := by
    intro r hr i
    have hZ_meas : Measurable (fun ω ↦ dotProduct (Y i ω) u) := by
      simp only [dotProduct]; exact Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp (hY_meas i)).mul_const (u j)
    have hK_lt : subgaussianPsi2Norm (fun ω ↦ dotProduct (Y i ω) u) μ < K :=
      (hpsi2 i).2.trans_lt (lt_two_mul_self (mul_pos hσ_pos (Real.sqrt_pos.mpr hS_pos)))
    obtain ⟨hexp_int, hexp_le⟩ := (hpsi2 i).1.exists_exp_integral_le_two hK_lt
    exact integrable_exp_mul_and_mgf_le_of_psi2 hZ_meas hK_pos (hpsi2 i).1.integrable_sq
      hexp_int hexp_le (hsec i) hquad_le hr
  let sumW : Ω → ℝ := ∑ i : Fin m, (g ∘ Y i)
  have hsumW_eq : ∀ ω, sumW ω = ∑ i : Fin m, ((dotProduct (Y i ω) u) ^ 2 - dotProduct u (S *ᵥ u)) :=
    fun ω ↦ by simp [sumW, g]
  have h_int_pos : Integrable (fun ω ↦ Real.exp (s * sumW ω)) μ :=
    hW_indep.integrable_exp_mul_sum hW_meas fun i _ ↦ (hW_mgf s hs_abs i).1
  have h_int_neg : Integrable (fun ω ↦ Real.exp (s * (-sumW) ω)) μ := by
    rw [show (fun ω ↦ Real.exp (s * (-sumW) ω)) = fun ω ↦ Real.exp ((-s) * sumW ω) from
      funext fun ω ↦ by simp [mul_neg, neg_mul]]
    exact hW_indep.integrable_exp_mul_sum hW_meas fun i _ ↦ (hW_mgf (-s) hms_abs i).1
  have hmgf_sum : ∀ r : ℝ, |r| ≤ 1 / (4 * K ^ 2) →
      ProbabilityTheory.mgf sumW μ r ≤ Real.exp ((m : ℝ) * (24 * K ^ 4 * r ^ 2)) := by
    intro r hr; rw [ProbabilityTheory.iIndepFun.mgf_sum hW_indep hW_meas Finset.univ]
    calc ∏ i : Fin m, ProbabilityTheory.mgf (g ∘ Y i) μ r
      _ ≤ ∏ _i : Fin m, Real.exp (24 * K ^ 4 * r ^ 2) := Finset.prod_le_prod₀
        (fun i _ ↦ ProbabilityTheory.mgf_nonneg) fun i _ ↦ (hW_mgf r hr i).2
      _ = Real.exp ((m : ℝ) * (24 * K ^ 4 * r ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hmgf_sum_neg : ProbabilityTheory.mgf (-sumW) μ s ≤
      Real.exp ((m : ℝ) * (24 * K ^ 4 * s ^ 2)) := by
    rw [ProbabilityTheory.mgf_neg]; simpa only [neg_sq] using hmgf_sum (-s) hms_abs
  have hexp_opt : (m : ℝ) * (24 * K ^ 4 * s ^ 2 - s * ε) ≤ -(Real.log 9 * (d : ℝ) + t) := by
    have h24 : 24 * K ^ 4 * s ^ 2 ≤ (1 / 2 : ℝ) * s * ε := by
      have h1 : 24 * K ^ 4 * s ≤ ε / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (by positivity)).trans_eq (by field_simp [hK_pos.ne']; ring)
      calc 24 * K ^ 4 * s ^ 2 = (24 * K ^ 4 * s) * s := by ring
        _ ≤ (ε / 2) * s := mul_le_mul_of_nonneg_right h1 hs_nn
        _ = (1 / 2 : ℝ) * s * ε := by ring
    have hsε : 3 * a ≤ (1 / 2 : ℝ) * s * ε := by
      have h_sq_part : 3 * a ≤ ε ^ 2 / (96 * K ^ 4) := by
        have hε_lb : 24 * K ^ 2 * Real.sqrt a ≤ ε :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha_nn) (by positivity)
        have hε_sq : (24 * K ^ 2) ^ 2 * a ≤ ε ^ 2 := by
          rw [← Real.sq_sqrt ha_nn, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hε_lb 2
        rw [le_div_iff₀ (by positivity)]
        calc 3 * a * (96 * K ^ 4) = 288 * K ^ 4 * a := by ring
          _ ≤ 576 * K ^ 4 * a := by gcongr; norm_num
          _ = (24 * K ^ 2) ^ 2 * a := by ring
          _ ≤ ε ^ 2 := hε_sq
      have h_lin_part : 3 * a ≤ ε / (8 * K ^ 2) := by
        have hε_lb : 24 * K ^ 2 * a ≤ ε := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.sqrt_nonneg a)) (by positivity)
        rw [le_div_iff₀ (by positivity)]; linarith
      rcases le_total (ε / (48 * K ^ 4)) (1 / (4 * K ^ 2)) with hmin | hmin
      · simp only [s, min_eq_left hmin]; exact h_sq_part.trans_eq (by ring)
      · simp only [s, min_eq_right hmin]; exact h_lin_part.trans_eq (by ring)
    have hma : (m : ℝ) * a = (d : ℝ) + t := by dsimp only [a]; field_simp [hm_pos.ne']
    have hlog_le : Real.log 9 * (d : ℝ) + t ≤ (m : ℝ) * (3 * a) := by
      linarith [mul_le_mul_of_nonneg_right log_nine_le_three (Nat.cast_nonneg d)]
    linarith [mul_le_mul_of_nonneg_left (show 24 * K ^ 4 * s ^ 2 - s * ε ≤ -(3 * a) by linarith)
      hm_pos.le]
  have htail : ∀ (T : Ω → ℝ), Integrable (fun ω ↦ Real.exp (s * T ω)) μ →
      ProbabilityTheory.mgf T μ s ≤ Real.exp ((m : ℝ) * (24 * K ^ 4 * s ^ 2)) →
      μ.real {ω | (m : ℝ) * ε ≤ T ω} ≤ ((9 : ℝ) ^ d)⁻¹ * Real.exp (-t) := fun T hTi hTm ↦ by
    calc μ.real {ω | (m : ℝ) * ε ≤ T ω}
      _ ≤ Real.exp (-s * ((m : ℝ) * ε)) * ProbabilityTheory.mgf T μ s :=
        ProbabilityTheory.measure_ge_le_exp_mul_mgf ((m : ℝ) * ε) hs_nn hTi
      _ ≤ Real.exp (-s * ((m : ℝ) * ε)) * Real.exp ((m : ℝ) * (24 * K ^ 4 * s ^ 2)) :=
        mul_le_mul_of_nonneg_left hTm (Real.exp_pos _).le
      _ = Real.exp ((m : ℝ) * (24 * K ^ 4 * s ^ 2 - s * ε)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(Real.log 9 * (d : ℝ) + t)) := Real.exp_le_exp.mpr hexp_opt
      _ = ((9 : ℝ) ^ d)⁻¹ * Real.exp (-t) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_mul, Real.exp_log (by norm_num),
          Real.rpow_natCast]
  have hsub : {ω | 96 * σ ^ 2 * Matrix.spectralNorm S * (Real.sqrt a + a) <
      |dotProduct u ((empiricalCov Y ω - S) *ᵥ u)|} ⊆
      {ω | (m : ℝ) * ε ≤ sumW ω} ∪ {ω | (m : ℝ) * ε ≤ -sumW ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω
    rw [← hε_eq, dotProduct_empiricalCov_sub_mulVec hm Y S ω u, ← hsumW_eq ω, abs_mul,
      abs_of_pos (inv_pos.mpr hm_pos)] at hω
    have hlt : (m : ℝ) * ε < |sumW ω| := by
      have hmul := mul_lt_mul_of_pos_left hω hm_pos
      rw [← mul_assoc (m : ℝ) (m : ℝ)⁻¹ _, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
      exact hmul
    rcases le_or_gt 0 (sumW ω) with hW | hW
    · left; rw [abs_of_nonneg hW] at hlt; exact hlt.le
    · right; rw [abs_of_neg hW] at hlt; exact hlt.le
  calc μ.real {ω | 96 * σ ^ 2 * Matrix.spectralNorm S * (Real.sqrt a + a) <
        |dotProduct u ((empiricalCov Y ω - S) *ᵥ u)|}
    _ ≤ μ.real ({ω | (m : ℝ) * ε ≤ sumW ω} ∪ {ω | (m : ℝ) * ε ≤ -sumW ω}) :=
      measureReal_mono hsub
    _ ≤ μ.real {ω | (m : ℝ) * ε ≤ sumW ω} + μ.real {ω | (m : ℝ) * ε ≤ -sumW ω} :=
      measureReal_union_le _ _
    _ ≤ ((9 : ℝ) ^ d)⁻¹ * Real.exp (-t) + ((9 : ℝ) ^ d)⁻¹ * Real.exp (-t) :=
      add_le_add (htail sumW h_int_pos (hmgf_sum s hs_abs))
        (htail (-sumW) h_int_neg hmgf_sum_neg)
    _ = 2 * ((9 : ℝ) ^ d)⁻¹ * Real.exp (-t) := by ring

/-- Universal-constant multi-source empirical covariance operator-norm concentration under
Condition 1 (`SubgaussianSourceSamples`). -/
theorem exists_const_subgaussian_cov_opNorm_concentration :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {L d : ℕ} {n : Fin L → ℕ} {n_min : ℕ}
        {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
        {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ},
        SubgaussianSourceSamples μ n X Sigma σ →
        (∀ l : Fin L, n_min ≤ n l) → 0 < n_min →
        ∀ {t : ℝ}, 0 ≤ t →
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω | ∀ l : Fin L,
              Matrix.spectralNorm (empiricalSourceCov X ω l - Sigma l) ≤
                C * σ ^ 2 * Matrix.spectralNorm (Sigma l) *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) +
                    ((d : ℝ) + t) / (n_min : ℝ))} := by
  refine ⟨192, by norm_num, ?_⟩
  intro Ω _ μ _ L d n n_min X Sigma σ h_sub hn hn_pos t ht
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d))
      (η := (1 / 4 : ℝ≥0)) (by norm_num)
  have hN_card9 : (N.card : ℝ) ≤ (9 : ℝ) ^ d := by
    rw [div_eq_mul_inv] at hN_card
    exact hN_card.trans_eq (by
      rw [show (1 + 2 * (((1 / 4 : ℝ≥0) : ℝ))⁻¹) = 9 by norm_num, finrank_euclideanSpace_fin])
  let R : Fin L → ℝ := fun l ↦ 96 * σ ^ 2 * Matrix.spectralNorm (Sigma l) *
    (Real.sqrt (((d : ℝ) + t) / (n l : ℝ)) + ((d : ℝ) + t) / (n l : ℝ))
  let Good : Set Ω := {ω | ∀ l : Fin L, ∀ u ∈ N,
    |dotProduct u.ofLp ((empiricalSourceCov X ω l - Sigma l) *ᵥ u.ofLp)| ≤ R l}
  have hGood_meas : MeasurableSet Good := by
    rw [show Good = ⋂ l : Fin L, ⋂ u ∈ N,
        {ω | |dotProduct u.ofLp ((empiricalSourceCov X ω l - Sigma l) *ᵥ u.ofLp)| ≤ R l} from by
      ext ω; simp [Good]]
    exact MeasurableSet.iInter fun l ↦ Finset.measurableSet_biInter N fun u _ ↦
      measurableSet_le
        (measurable_abs_quadForm_empiricalSourceCov_sub h_sub.measurable_samples Sigma l u)
        measurable_const
  have hGood_sub : Good ⊆ {ω | ∀ l : Fin L,
      Matrix.spectralNorm (empiricalSourceCov X ω l - Sigma l) ≤
        192 * σ ^ 2 * Matrix.spectralNorm (Sigma l) *
          (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ))} := by
    intro ω hω l
    have hsymm : (empiricalSourceCov X ω l - Sigma l).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, empiricalSourceCov_def,
        (isSymm_empiricalCov (X l) ω).eq, (h_sub.sigma_symm l).eq]
    have hnet : Matrix.spectralNorm (empiricalSourceCov X ω l - Sigma l) ≤ 2 * R l :=
      spectralNorm_le_two_mul_of_isCover_sphere hsymm hN_sub hN_cov
        (by dsimp only [R]; exact mul_nonneg (mul_nonneg (by positivity)
          (Matrix.spectralNorm_nonneg (Sigma l))) (by positivity)) (hω l)
    have hdiv_le : ((d : ℝ) + t) / (n l : ℝ) ≤ ((d : ℝ) + t) / (n_min : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hn_pos) (Nat.cast_le.mpr (hn l))
    calc Matrix.spectralNorm (empiricalSourceCov X ω l - Sigma l)
      _ ≤ 2 * R l := hnet
      _ = 192 * σ ^ 2 * Matrix.spectralNorm (Sigma l) *
          (Real.sqrt (((d : ℝ) + t) / (n l : ℝ)) + ((d : ℝ) + t) / (n l : ℝ)) := by
        dsimp only [R]; ring
      _ ≤ 192 * σ ^ 2 * Matrix.spectralNorm (Sigma l) *
          (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hdiv_le) hdiv_le)
          (mul_nonneg (by positivity) (Matrix.spectralNorm_nonneg (Sigma l)))
  have hbad_le : ∀ l : Fin L, ∀ u ∈ N,
      μ.real {ω | R l < |dotProduct u.ofLp ((empiricalSourceCov X ω l - Sigma l) *ᵥ u.ofLp)|} ≤
        2 * ((9 : ℝ) ^ d)⁻¹ * Real.exp (-t) := by
    intro l u huN
    rcases (Matrix.spectralNorm_nonneg (Sigma l)).eq_or_lt with hS0 | hS_pos
    · have hS_zero : Matrix.spectralNorm (Sigma l) = 0 := hS0.symm
      have hSigma0 : Sigma l = 0 := (Matrix.spectralNorm_eq_zero_iff (Sigma l)).mp hS_zero
      have hR0 : R l = 0 := by dsimp only [R]; rw [hS_zero]; simp
      have hae_coord : ∀ i : Fin (n l), ∀ a : Fin d, (fun ω ↦ X l i ω a) =ᵐ[μ] 0 := fun i a ↦ by
        have hproj := h_sub.subgaussian_proj l i (Pi.single a (1 : ℝ)) (by
          simp [dotProduct, Pi.single_apply])
        rw [show (fun ω ↦ dotProduct (X l i ω) (Pi.single a (1 : ℝ))) = fun ω ↦ X l i ω a from
          funext fun ω ↦ by simp [dotProduct, Pi.single_apply]] at hproj
        exact hproj.1.ae_eq_zero_of_norm_eq_zero (le_antisymm (by simpa [hS_zero] using hproj.2)
          (subgaussianPsi2Norm_nonneg _ _))
      have hae_all : ∀ᵐ ω ∂μ, ∀ i : Fin (n l), ∀ a : Fin d, X l i ω a = 0 := by
        rw [MeasureTheory.ae_all_iff]; intro i; rw [MeasureTheory.ae_all_iff]; exact hae_coord i
      have hnull : μ {ω | R l < |dotProduct u.ofLp ((empiricalSourceCov X ω l - Sigma l) *ᵥ
          u.ofLp)|} = 0 := by
        refine MeasureTheory.measure_mono_null_ae ?_ (measure_empty (μ := μ))
        filter_upwards [hae_all] with ω hω hmem
        have hemp0 : empiricalSourceCov X ω l = 0 := by ext a b; simp [empiricalSourceCov_apply, hω]
        rw [hR0, hemp0, hSigma0, sub_zero, Matrix.zero_mulVec, dotProduct_zero, abs_zero] at hmem
        exact lt_irrefl 0 hmem
      rw [MeasureTheory.measureReal_def, hnull, ENNReal.toReal_zero]; positivity
    · have hu_dot : dotProduct u.ofLp u.ofLp = 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp (hN_sub huN), one_pow]
        rw [EuclideanSpace.real_norm_sq_eq] at hsq; simpa [dotProduct, sq] using hsq
      have hm_pos : 0 < n l := lt_of_lt_of_le hn_pos (hn l)
      exact measureReal_abs_quadForm_gt_le hm_pos h_sub.sigma_nonneg hS_pos
        (h_sub.spectralNorm_le_sigma_sq_mul l hm_pos) (h_sub.measurable_samples l)
        (h_sub.indep_samples l) u.ofLp (fun i ↦ h_sub.subgaussian_proj l i u.ofLp hu_dot)
        (fun i ↦ h_sub.integral_dotProduct_sq_eq l i u.ofLp) ht
  have hcompl_le : μ.real Goodᶜ ≤ 2 * (L : ℝ) * Real.exp (-t) := by
    rw [show Goodᶜ = ⋃ l : Fin L, ⋃ u ∈ N,
        {ω | R l < |dotProduct u.ofLp ((empiricalSourceCov X ω l - Sigma l) *ᵥ u.ofLp)|} from by
      ext ω; simp [Good]]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ l : Fin L, μ.real (⋃ u ∈ N,
          {ω | R l < |dotProduct u.ofLp ((empiricalSourceCov X ω l - Sigma l) *ᵥ u.ofLp)|})
      _ ≤ ∑ l : Fin L, ∑ u ∈ N,
          μ.real {ω | R l < |dotProduct u.ofLp ((empiricalSourceCov X ω l - Sigma l) *ᵥ u.ofLp)|} :=
        Finset.sum_le_sum fun l _ ↦ measureReal_biUnion_finset_le N _
      _ ≤ ∑ _ : Fin L, ∑ _ ∈ N, (2 * ((9 : ℝ) ^ d)⁻¹ * Real.exp (-t)) :=
        Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun u hu ↦ hbad_le l u hu
      _ = (L : ℝ) * ((N.card : ℝ) * (2 * ((9 : ℝ) ^ d)⁻¹ * Real.exp (-t))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * ((9 : ℝ) ^ d * (2 * ((9 : ℝ) ^ d)⁻¹ * Real.exp (-t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN_card9 (by positivity))
          (Nat.cast_nonneg L)
      _ = 2 * (L : ℝ) * Real.exp (-t) := by
        have h9 : (9 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
        rw [show (9 : ℝ) ^ d * (2 * ((9 : ℝ) ^ d)⁻¹ * Real.exp (-t)) =
            2 * ((9 : ℝ) ^ d * ((9 : ℝ) ^ d)⁻¹) * Real.exp (-t) by ring,
          mul_inv_cancel₀ h9, mul_one]; ring
  have hGood_ge : 1 - 2 * (L : ℝ) * Real.exp (-t) ≤ μ.real Good := by
    have hc := MeasureTheory.probReal_compl_eq_one_sub hGood_meas (μ := μ); linarith
  exact hGood_ge.trans (measureReal_mono hGood_sub)

/-! ### 3. Deterministic Perturbation Bridges and `\label{lemma: obj val diff}` -/

/-- Upper bound on the empirical maximum source operator norm from an entrywise operator-norm
deviation bound across sources. -/
theorem maxSourceOpNorm_le_of_forall_abs_sub_le {L d : ℕ}
    {SigmaHat Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ l : Fin L, |Matrix.spectralNorm (SigmaHat l) - Matrix.spectralNorm (Sigma l)| ≤ ε) :
    maxSourceOpNorm SigmaHat ≤ maxSourceOpNorm Sigma + ε := by
  rcases isEmpty_or_nonempty (Fin L) with hL | hL
  · rw [maxSourceOpNorm_def, maxSourceOpNorm_def, Real.iSup_of_isEmpty, Real.iSup_of_isEmpty,
      zero_add]; exact hε
  · rw [maxSourceOpNorm_def]; refine ciSup_le fun l ↦ ?_
    linarith [(abs_sub_le_iff.mp (h l)).1, spectralNorm_le_maxSourceOpNorm Sigma l]

/-- Uniform Fantope trace-inner-product bound from per-source operator-norm error bounds. -/
theorem abs_traceInner_weightedCov_sub_le_of_forall_opNorm_le {L d k : ℕ}
    {SigmaHat Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {δ : ℝ}
    (hop : ∀ l : Fin L, Matrix.spectralNorm (SigmaHat l - Sigma l) ≤ δ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k)
    {ω' : Fin L → ℝ} (hω' : ω' ∈ probSimplex L) :
    |traceInner (weightedCov SigmaHat ω') M - traceInner (weightedCov Sigma ω') M| ≤
      δ * (k : ℝ) := by
  have hω'_c := mem_probSimplex_iff_coords.mp hω'
  rw [traceInner_weightedCov_left, traceInner_weightedCov_left, ← Finset.sum_sub_distrib]
  calc |∑ l : Fin L, (ω' l * traceInner (SigmaHat l) M - ω' l * traceInner (Sigma l) M)|
    _ = |∑ l : Fin L, ω' l * traceInner (SigmaHat l - Sigma l) M| :=
      congrArg abs (Finset.sum_congr rfl fun l _ ↦ by rw [traceInner_sub_left, mul_sub])
    _ ≤ ∑ l : Fin L, |ω' l * traceInner (SigmaHat l - Sigma l) M| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin L, ω' l * |traceInner (SigmaHat l - Sigma l) M| :=
      Finset.sum_congr rfl fun l _ ↦ by rw [abs_mul, abs_of_nonneg (hω'_c.1 l)]
    _ ≤ ∑ l : Fin L, ω' l * (δ * (k : ℝ)) :=
      Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
        ((abs_traceInner_le_spectralNorm_mul_of_mem_fantope _ hM).trans
          (mul_le_mul_of_nonneg_right (hop l) (Nat.cast_nonneg k))) (hω'_c.1 l)
    _ = (∑ l : Fin L, ω' l) * (δ * (k : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ = δ * (k : ℝ) := by rw [hω'_c.2, one_mul]

/-- Uniform worst-case explained-variance perturbation bound over `fantope d k` for `0 < L`. -/
theorem abs_worstCaseExplainedVar_sub_le_of_forall_opNorm_le {L d k : ℕ} (hL : 0 < L)
    {SigmaHat Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {δ : ℝ}
    (hop : ∀ l : Fin L, Matrix.spectralNorm (SigmaHat l - Sigma l) ≤ δ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    |worstCaseExplainedVar SigmaHat M - worstCaseExplainedVar Sigma M| ≤ δ * (k : ℝ) := by
  refine abs_worstCaseExplainedVar_sub_le hL SigmaHat Sigma M fun l ↦ ?_
  rw [← traceInner_sub_left]
  exact (abs_traceInner_le_spectralNorm_mul_of_mem_fantope _ hM).trans
    (mul_le_mul_of_nonneg_right (hop l) (Nat.cast_nonneg k))

private lemma iSup_fin_le_of_forall_le {L : ℕ} (f : Fin L → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ l : Fin L, f l ≤ B) : (⨆ l : Fin L, f l) ≤ B := by
  rcases isEmpty_or_nonempty (Fin L) with hL | hL
  · rw [Real.iSup_of_isEmpty]; exact hB
  · exact ciSup_le hf

private lemma abs_spectralNorm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    |Matrix.spectralNorm A - Matrix.spectralNorm B| ≤ Matrix.spectralNorm (A - B) := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · have h := Matrix.spectralNorm_add_le (A - B) B; rw [sub_add_cancel] at h; linarith
  · have h := Matrix.spectralNorm_add_le (B - A) A
    rw [sub_add_cancel, Matrix.spectralNorm_sub_rev] at h; linarith

/-- **Repaired Lemma (`\label{lemma: obj val diff}`, `main.tex:2015–2025`, `2029`)**:
under `SubgaussianSourceSamples` (`\label{cond: subgauss}`), there exists a universal constant
`C > 0` such that for any `t ≥ 0`, with probability at least `1 - 2 * L * Real.exp (-t)`,
both operator-norm and Fantope supremum error bounds hold simultaneously together with the
per-source operator-norm concentration and uniform simplex-weighted objective bound. -/
theorem exists_const_subgaussian_obj_val_diff :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {L d k : ℕ} {n : Fin L → ℕ} {n_min : ℕ}
        {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
        {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ},
        SubgaussianSourceSamples μ n X Sigma σ →
        (∀ l : Fin L, n_min ≤ n l) → 0 < n_min →
        ∀ {t : ℝ}, 0 ≤ t →
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω |
              (∀ l : Fin L, Matrix.spectralNorm (empiricalSourceCov X ω l - Sigma l) ≤
                C * σ ^ 2 * Matrix.spectralNorm (Sigma l) *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ))) ∧
              (∀ l : Fin L, |Matrix.spectralNorm (empiricalSourceCov X ω l) -
                  Matrix.spectralNorm (Sigma l)| ≤ C * σ ^ 2 * maxSourceOpNorm Sigma *
                    (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ))) ∧
              ((⨆ l : Fin L, |Matrix.spectralNorm (empiricalSourceCov X ω l) -
                  Matrix.spectralNorm (Sigma l)|) ≤ C * σ ^ 2 * maxSourceOpNorm Sigma *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ))) ∧
              (∀ l : Fin L, ∀ M ∈ fantope d k,
                |traceInner (empiricalSourceCov X ω l - Sigma l) M| ≤
                  C * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) *
                    (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ))) ∧
              ((⨆ l : Fin L, sSup ((fun M ↦
                  |traceInner (empiricalSourceCov X ω l - Sigma l) M|) '' fantope d k)) ≤
                C * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ))) ∧
              (∀ M ∈ fantope d k, ∀ ω' ∈ probSimplex L,
                |traceInner (weightedCov (empiricalSourceCov X ω) ω') M -
                  traceInner (weightedCov Sigma ω') M| ≤
                  C * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) *
                    (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ)))} := by
  obtain ⟨C, hC_pos, hconc⟩ := exists_const_subgaussian_cov_opNorm_concentration
  refine ⟨C, hC_pos, ?_⟩
  intro Ω _ μ _ L d k n n_min X Sigma σ h_sub hn hn_pos t ht
  refine (hconc h_sub hn hn_pos ht).trans (measureReal_mono fun ω hω ↦ ?_)
  let rad : ℝ := Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) + ((d : ℝ) + t) / (n_min : ℝ)
  have hrad_nn : 0 ≤ rad := by dsimp only [rad]; positivity
  have hmax_nn : 0 ≤ maxSourceOpNorm Sigma := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp [maxSourceOpNorm_def]
    · exact maxSourceOpNorm_nonneg hL Sigma
  let δ : ℝ := C * σ ^ 2 * maxSourceOpNorm Sigma * rad
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
  have hop_max : ∀ l : Fin L, Matrix.spectralNorm (empiricalSourceCov X ω l - Sigma l) ≤ δ :=
    fun l ↦ (hω l).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (spectralNorm_le_maxSourceOpNorm Sigma l) (by positivity)) hrad_nn)
  have habs_op : ∀ l : Fin L,
      |Matrix.spectralNorm (empiricalSourceCov X ω l) - Matrix.spectralNorm (Sigma l)| ≤ δ :=
    fun l ↦ (abs_spectralNorm_sub_le (empiricalSourceCov X ω l) (Sigma l)).trans (hop_max l)
  have hiSup_op : (⨆ l : Fin L,
      |Matrix.spectralNorm (empiricalSourceCov X ω l) - Matrix.spectralNorm (Sigma l)|) ≤ δ :=
    iSup_fin_le_of_forall_le _ hδ_nn habs_op
  have hδk_eq : δ * (k : ℝ) = C * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * rad := by
    dsimp only [δ]; ring
  have hfant : ∀ l : Fin L, ∀ M ∈ fantope d k,
      |traceInner (empiricalSourceCov X ω l - Sigma l) M| ≤
        C * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * rad := fun l M hM ↦ by
    rw [← hδk_eq]; exact (abs_traceInner_le_spectralNorm_mul_of_mem_fantope _ hM).trans
      (mul_le_mul_of_nonneg_right (hop_max l) (Nat.cast_nonneg k))
  have hiSup_fant : (⨆ l : Fin L, sSup ((fun M ↦
      |traceInner (empiricalSourceCov X ω l - Sigma l) M|) '' fantope d k)) ≤
        C * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * rad := by
    have hB_nn : 0 ≤ C * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * rad := by
      rw [← hδk_eq]; positivity
    refine iSup_fin_le_of_forall_le _ hB_nn fun l ↦ Real.sSup_le ?_ hB_nn
    rintro _ ⟨M, hM, rfl⟩; exact hfant l M hM
  have hmix : ∀ M ∈ fantope d k, ∀ ω' ∈ probSimplex L,
      |traceInner (weightedCov (empiricalSourceCov X ω) ω') M -
        traceInner (weightedCov Sigma ω') M| ≤
          C * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * rad := fun M hM ω' hω' ↦ by
    rw [← hδk_eq]; exact abs_traceInner_weightedCov_sub_le_of_forall_opNorm_le hop_max hM hω'
  exact ⟨hω, habs_op, hiSup_op, hfant, hiSup_fant, hmix⟩

end SubgaussianConcentration

end Papers.arxiv_2505_00940
