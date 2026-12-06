module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Beslikas, "Composition Operators
   and Rational Inner Functions II: Boundedness between two different Bergman Spaces",
   arXiv:2509.04366, https://arxiv.org/abs/2509.04366. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2509_04366.Defs
public import Papers.arxiv_2509_04366.VolumeEstimate

import PaperLib.Analysis.SeveralComplexVariablesDbar.AnalyticLojasiewicz
import Mathlib.Analysis.Analytic.Constructions

/-!
# Łojasiewicz Distance Bounds and Preimage Volume Estimates for Rational Inner Functions

Establishes real-analyticity of bivariate polynomial norm-squared functions on `ℂ × ℂ`, derives a
global Łojasiewicz distance inequality for real-analytic functions on compact subsets of `ℂ × ℂ`
from the local real-analytic Łojasiewicz theorem on `Fin n → ℝ`, and deduces both fixed-level and
uniform-in-`ζ ∈ 𝕋` boundary-product lower bounds and weighted Bergman preimage volume estimates
for rational inner functions on the open unit bidisc.

## Main declarations

* `Papers.arxiv_2509_04366.analyticAt_evalPair_real`,
  `Papers.arxiv_2509_04366.analyticAt_norm_evalPair_sq`,
  `Papers.arxiv_2509_04366.analyticAt_norm_sq_sub_norm_sq`:
  real-analyticity on `ℂ × ℂ` of bivariate complex polynomial evaluations, squared norms
  `z ↦ ‖evalPair q z‖ ^ 2`, and norm-squared differences
  `z ↦ ‖evalPair p z‖ ^ 2 - ‖evalPair q z‖ ^ 2`.
* `Papers.arxiv_2509_04366.exists_lojasiewicz_on_compact`:
  global Łojasiewicz distance inequality `c * infDist z {F = 0} ^ N ≤ |F z|` on any compact subset
  `K ⊆ ℂ × ℂ` for a function `F : ℂ × ℂ → ℝ` real-analytic at every point of `K` with nonempty
  zero locus.
* `Papers.arxiv_2509_04366.exists_rifFun_sub_zeta_lower`,
  `Papers.arxiv_2509_04366.rifFun_sublevel_subset_boundaryProdSublevel`,
  `Papers.arxiv_2509_04366.exists_rifFun_preimage_volume_log_bound`:
  fixed-`ζ` boundary-product lower bound `c * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ q ≤
  ‖rifFun p z - ζ‖`, sublevel inclusion into `boundaryProdSublevel`, and logarithmic weighted
  Bergman volume estimate `V_β({‖φ - ζ‖ < δ}) ≤ C * δ ^ ((β + 1) / q) * log (1 / δ)` for small
  `δ > 0`.
* `Papers.arxiv_2509_04366.exists_uniform_rifFun_sub_torus_lower`,
  `Papers.arxiv_2509_04366.rifFun_torus_sublevel_subset_boundaryProdSublevel`:
  uniform-in-`ζ` (`‖ζ‖ = 1`) boundary-product lower bound for non-constant rational inner
  functions via the Łojasiewicz inequality applied to `‖p(z)‖ ^ 2 - ‖p̃(z)‖ ^ 2`, together with
  the uniform sublevel inclusion into `boundaryProdSublevel`.

## Source correspondence

* `main.tex` (`arXiv:2509.04366`):
  - Remark 2.3 (lines 60–62) and Theorem 2.5 (equations (2.1)–(2.3), lines 74–95):
    `analyticAt_norm_evalPair_sq`, `analyticAt_norm_sq_sub_norm_sq`,
    `exists_lojasiewicz_on_compact`, `exists_rifFun_sub_zeta_lower`,
    `rifFun_sublevel_subset_boundaryProdSublevel`, `exists_rifFun_preimage_volume_log_bound`,
    `exists_uniform_rifFun_sub_torus_lower`,
    `rifFun_torus_sublevel_subset_boundaryProdSublevel`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_04366

open Filter MeasureTheory Metric MvPolynomial Set Topology
open scoped ENNReal Real

/-! ### Real-Analyticity of Bivariate Polynomial Norm-Squared Functions -/

section RealAnalyticity

/-- Every bivariate complex polynomial evaluation `z ↦ evalPair q z` is real-analytic at every
point `z₀ : ℂ × ℂ`. -/
theorem analyticAt_evalPair_real (q : MvPolynomial (Fin 2) ℂ) (z₀ : ℂ × ℂ) :
    AnalyticAt ℝ (evalPair q) z₀ := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    have heq : evalPair (MvPolynomial.C c) = fun _ : ℂ × ℂ ↦ c := by
      ext z; simp
    rw [heq]
    exact analyticAt_const
  | add p₁ p₂ hp₁ hp₂ =>
    have heq : evalPair (p₁ + p₂) = fun z : ℂ × ℂ ↦ evalPair p₁ z + evalPair p₂ z := by
      ext z; simp
    rw [heq]
    exact hp₁.add hp₂
  | mul_X p₁ i hp₁ =>
    have heq : evalPair (p₁ * MvPolynomial.X i) =
        fun z : ℂ × ℂ ↦ evalPair p₁ z * evalPair (MvPolynomial.X i) z := by
      ext z; simp
    rw [heq]
    have hXi : AnalyticAt ℝ (evalPair (MvPolynomial.X i)) z₀ := by
      fin_cases i
      · change AnalyticAt ℝ (evalPair (MvPolynomial.X (0 : Fin 2))) z₀
        have h0 : evalPair (MvPolynomial.X (0 : Fin 2)) = ContinuousLinearMap.fst ℝ ℂ ℂ := by
          ext z; simp
        rw [h0]
        exact (ContinuousLinearMap.fst ℝ ℂ ℂ).analyticAt z₀
      · change AnalyticAt ℝ (evalPair (MvPolynomial.X (1 : Fin 2))) z₀
        have h1 : evalPair (MvPolynomial.X (1 : Fin 2)) = ContinuousLinearMap.snd ℝ ℂ ℂ := by
          ext z; simp
        rw [h1]
        exact (ContinuousLinearMap.snd ℝ ℂ ℂ).analyticAt z₀
    exact hp₁.mul hXi

/-- For every bivariate polynomial `q : MvPolynomial (Fin 2) ℂ`, the squared norm
`z ↦ ‖evalPair q z‖ ^ 2` is real-analytic at every point `z₀ : ℂ × ℂ`. -/
theorem analyticAt_norm_evalPair_sq (q : MvPolynomial (Fin 2) ℂ) (z₀ : ℂ × ℂ) :
    AnalyticAt ℝ (fun z : ℂ × ℂ ↦ ‖evalPair q z‖ ^ 2) z₀ := by
  have heq : (fun z : ℂ × ℂ ↦ ‖evalPair q z‖ ^ 2) =
      fun z : ℂ × ℂ ↦ (Complex.reCLM (evalPair q z)) ^ 2 +
        (Complex.imCLM (evalPair q z)) ^ 2 := by
    ext z
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  rw [heq]
  have hre : AnalyticAt ℝ (fun z : ℂ × ℂ ↦ Complex.reCLM (evalPair q z)) z₀ :=
    (Complex.reCLM.analyticAt (evalPair q z₀)).comp (analyticAt_evalPair_real q z₀)
  have him : AnalyticAt ℝ (fun z : ℂ × ℂ ↦ Complex.imCLM (evalPair q z)) z₀ :=
    (Complex.imCLM.analyticAt (evalPair q z₀)).comp (analyticAt_evalPair_real q z₀)
  exact (hre.pow 2).add (him.pow 2)

/-- For any bivariate polynomials `p, q : MvPolynomial (Fin 2) ℂ`, the difference of squared norms
`z ↦ ‖evalPair p z‖ ^ 2 - ‖evalPair q z‖ ^ 2` is real-analytic at every point `z₀ : ℂ × ℂ`. -/
theorem analyticAt_norm_sq_sub_norm_sq (p q : MvPolynomial (Fin 2) ℂ) (z₀ : ℂ × ℂ) :
    AnalyticAt ℝ (fun z : ℂ × ℂ ↦ ‖evalPair p z‖ ^ 2 - ‖evalPair q z‖ ^ 2) z₀ :=
  (analyticAt_norm_evalPair_sq p z₀).sub (analyticAt_norm_evalPair_sq q z₀)

end RealAnalyticity

/-! ### Global Łojasiewicz Distance Inequality on Compact Subsets of `ℂ × ℂ` -/

section CompactLojasiewicz

/-- Local Łojasiewicz distance bound around a zero `z₀` of a real-analytic function `F : ℂ × ℂ → ℝ`,
transferred from `Complex.exists_lojasiewicz_dist_bound_pi` via a continuous `ℝ`-linear
equivalence `(Fin n → ℝ) ≃L[ℝ] ℂ × ℂ`. -/
private lemma exists_local_lojasiewicz_of_zero {F : ℂ × ℂ → ℝ} {z₀ : ℂ × ℂ}
    (hF : AnalyticAt ℝ F z₀) (hz₀ : F z₀ = 0) :
    ∃ (r : ℝ) (N : ℕ) (c : ℝ), 0 < r ∧ 1 ≤ N ∧ 0 < c ∧
      ∀ z ∈ Metric.ball z₀ r, c * Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ N ≤ |F z| := by
  let n : ℕ := Module.finrank ℝ (ℂ × ℂ)
  let e : (Fin n → ℝ) ≃L[ℝ] (ℂ × ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  let f₀ : (Fin n → ℝ) → ℝ := fun y ↦ F (z₀ + e y)
  have hf₀_an : AnalyticAt ℝ f₀ 0 :=
    hF.comp_of_eq (analyticAt_const.add (e.toContinuousLinearMap.analyticAt 0)) (by simp)
  have hf₀0 : f₀ 0 = 0 := by simp [f₀, hz₀]
  obtain ⟨δ₀, C₀, N, hδ₀, hC₀, hN, hbnd₀⟩ :=
    Complex.exists_lojasiewicz_dist_bound_pi n f₀ hf₀_an hf₀0
  set M₁ : ℝ := ‖(e : (Fin n → ℝ) →L[ℝ] ℂ × ℂ)‖ + 1
  set M₂ : ℝ := ‖(e.symm : ℂ × ℂ →L[ℝ] (Fin n → ℝ))‖ + 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  refine ⟨δ₀ / M₂, N, (M₁ ^ N * C₀)⁻¹, div_pos hδ₀ hM₂, hN, by positivity, fun z hz ↦ ?_⟩
  let y : Fin n → ℝ := e.symm (z - z₀)
  have hy_ball : y ∈ Metric.ball (0 : Fin n → ℝ) δ₀ := by
    rw [mem_ball_zero_iff]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    calc ‖y‖ ≤ ‖(e.symm : ℂ × ℂ →L[ℝ] (Fin n → ℝ))‖ * ‖z - z₀‖ :=
          e.symm.toContinuousLinearMap.le_opNorm (z - z₀)
      _ ≤ M₂ * ‖z - z₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < M₂ * (δ₀ / M₂) := mul_lt_mul_of_pos_left hz hM₂
      _ = δ₀ := mul_div_cancel₀ _ hM₂.ne'
  have hne_u : ({u : Fin n → ℝ | f₀ u = 0}).Nonempty := ⟨0, hf₀0⟩
  have : Nonempty {u : Fin n → ℝ | f₀ u = 0} := hne_u.to_subtype
  have hinf : Metric.infDist z {w : ℂ × ℂ | F w = 0} ≤
      M₁ * Metric.infDist y {u : Fin n → ℝ | f₀ u = 0} := by
    conv_rhs => rw [Metric.infDist_eq_iInf, Real.mul_iInf_of_nonneg hM₁.le]
    refine le_ciInf fun ⟨u, hu⟩ ↦ ?_
    have hmem : z₀ + e u ∈ {w : ℂ × ℂ | F w = 0} := hu
    have hdiff : z - (z₀ + e u) = e (y - u) := by
      dsimp only [y]
      rw [map_sub, e.apply_symm_apply]
      abel
    calc Metric.infDist z {w : ℂ × ℂ | F w = 0}
        ≤ dist z (z₀ + e u) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖e (y - u)‖ := by rw [dist_eq_norm, hdiff]
      _ ≤ ‖(e : (Fin n → ℝ) →L[ℝ] ℂ × ℂ)‖ * ‖y - u‖ :=
          e.toContinuousLinearMap.le_opNorm (y - u)
      _ ≤ M₁ * dist y u := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hfy : f₀ y = F z := by
    dsimp only [f₀, y]
    rw [e.apply_symm_apply, add_sub_cancel]
  have hpow : Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ N ≤ (M₁ ^ N * C₀) * |F z| := by
    calc Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ N
        ≤ (M₁ * Metric.infDist y {u : Fin n → ℝ | f₀ u = 0}) ^ N :=
          pow_le_pow_left₀ Metric.infDist_nonneg hinf N
      _ = M₁ ^ N * Metric.infDist y {u : Fin n → ℝ | f₀ u = 0} ^ N := mul_pow _ _ _
      _ ≤ M₁ ^ N * (C₀ * |f₀ y|) :=
          mul_le_mul_of_nonneg_left (hbnd₀ y hy_ball) (by positivity)
      _ = (M₁ ^ N * C₀) * |F z| := by rw [hfy]; ring
  have hMC_pos : 0 < M₁ ^ N * C₀ := by positivity
  calc (M₁ ^ N * C₀)⁻¹ * Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ N
      ≤ (M₁ ^ N * C₀)⁻¹ * ((M₁ ^ N * C₀) * |F z|) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = |F z| := inv_mul_cancel_left₀ hMC_pos.ne' |F z|

/-- Local Łojasiewicz-type bound around any point `x ∈ K` (vanishing or non-vanishing) when
`Metric.infDist z {F = 0} ≤ D` on `K`. -/
private lemma exists_local_lojasiewicz_on_set {K : Set (ℂ × ℂ)} {F : ℂ × ℂ → ℝ}
    {D : ℝ} (hD : 1 ≤ D) (hD_bnd : ∀ z ∈ K, Metric.infDist z {w : ℂ × ℂ | F w = 0} ≤ D)
    {x : ℂ × ℂ} (hx_an : AnalyticAt ℝ F x) :
    ∃ (r : ℝ) (N : ℕ) (c : ℝ), 0 < r ∧ 1 ≤ N ∧ 0 < c ∧
      ∀ z ∈ K, z ∈ Metric.ball x r →
        c * Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ N ≤ |F z| := by
  by_cases hx0 : F x = 0
  · obtain ⟨r, N, c, hr, hN, hc, hbnd⟩ := exists_local_lojasiewicz_of_zero hx_an hx0
    exact ⟨r, N, c, hr, hN, hc, fun z _ hz ↦ hbnd z hz⟩
  · have hpos : 0 < |F x| := abs_pos.mpr hx0
    have hcont : ContinuousAt (fun z ↦ |F z|) x := hx_an.continuousAt.abs
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont (|F x| / 2) (half_pos hpos)
    have hD_pos : 0 < D := zero_lt_one.trans_le hD
    refine ⟨r, 1, (|F x| / 2) / D, hr, le_rfl, by positivity, fun z hzK hzB ↦ ?_⟩
    have hclose : |(|F z| - |F x|)| < |F x| / 2 := by
      simpa [Real.dist_eq] using hball hzB
    have hlow : |F x| / 2 ≤ |F z| := by linarith [(abs_lt.mp hclose).1]
    calc ((|F x| / 2) / D) * Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ 1
        = ((|F x| / 2) / D) * Metric.infDist z {w : ℂ × ℂ | F w = 0} := by rw [pow_one]
      _ ≤ ((|F x| / 2) / D) * D :=
          mul_le_mul_of_nonneg_left (hD_bnd z hzK) (by positivity)
      _ = |F x| / 2 := div_mul_cancel₀ _ hD_pos.ne'
      _ ≤ |F z| := hlow

/-- **Global Łojasiewicz distance inequality on a compact subset of `ℂ × ℂ`**: if `K ⊆ ℂ × ℂ` is
compact, `F : ℂ × ℂ → ℝ` is real-analytic at every point of `K`, and `{w | F w = 0}` is nonempty,
then there exist an integer exponent `N ≥ 1` and a constant `c > 0` such that
`c * Metric.infDist z {w | F w = 0} ^ N ≤ |F z|` for all `z ∈ K`. -/
theorem exists_lojasiewicz_on_compact {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    {F : ℂ × ℂ → ℝ} (hF : ∀ z ∈ K, AnalyticAt ℝ F z)
    (hZ_ne : {w : ℂ × ℂ | F w = 0}.Nonempty) :
    ∃ (N : ℕ) (c : ℝ), 1 ≤ N ∧ 0 < c ∧
      ∀ z ∈ K, c * Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ N ≤ |F z| := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, 1, le_rfl, zero_lt_one, fun _ hz ↦ False.elim hz⟩
  obtain ⟨w₀, hw₀⟩ := hZ_ne
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  set D : ℝ := max 1 (R + ‖w₀‖)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := zero_lt_one.trans_le hD1
  have hD_bnd : ∀ z ∈ K, Metric.infDist z {w : ℂ × ℂ | F w = 0} ≤ D := fun z hz ↦ by
    calc Metric.infDist z {w : ℂ × ℂ | F w = 0}
        ≤ dist z w₀ := Metric.infDist_le_dist_of_mem hw₀
      _ = ‖z - w₀‖ := dist_eq_norm z w₀
      _ ≤ ‖z‖ + ‖w₀‖ := norm_sub_le z w₀
      _ ≤ R + ‖w₀‖ := add_le_add_left (hR z hz) ‖w₀‖
      _ ≤ D := le_max_right _ _
  have hloc : ∀ x : K, ∃ (r : ℝ) (N : ℕ) (c : ℝ), 0 < r ∧ 1 ≤ N ∧ 0 < c ∧
      ∀ z ∈ K, z ∈ Metric.ball (x : ℂ × ℂ) r →
        c * Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ N ≤ |F z| :=
    fun x ↦ exists_local_lojasiewicz_on_set hD1 hD_bnd (hF x.1 x.2)
  choose r N_loc c_loc hr hN_loc hc_loc hbnd_loc using hloc
  have hcover : K ⊆ ⋃ x : K, Metric.ball (x : ℂ × ℂ) (r x) := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr ⟨z, hz⟩)⟩
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball (x : ℂ × ℂ) (r x))
    (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hK_ne
    have hz_u := hs_cov hz₀
    rw [mem_iUnion₂] at hz_u
    obtain ⟨x, hx_s, _⟩ := hz_u
    exact ⟨x, hx_s⟩
  set N : ℕ := s.sup N_loc
  have hN1 : 1 ≤ N := by
    obtain ⟨x₀, hx₀⟩ := hs_ne
    exact (hN_loc x₀).trans (Finset.le_sup hx₀)
  let c_adj : K → ℝ := fun x ↦ c_loc x * D ^ N_loc x / D ^ N
  have hc_adj_pos : ∀ x : K, 0 < c_adj x := fun x ↦ by
    dsimp only [c_adj]
    have := hc_loc x
    positivity
  set c : ℝ := s.inf' hs_ne c_adj
  have hc_pos : 0 < c := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hc_adj_pos x
  refine ⟨N, c, hN1, hc_pos, fun z hz ↦ ?_⟩
  have hz_u := hs_cov hz
  rw [mem_iUnion₂] at hz_u
  obtain ⟨x, hx_s, hz_ball⟩ := hz_u
  set d : ℝ := Metric.infDist z {w : ℂ × ℂ | F w = 0}
  have hd0 : 0 ≤ d := Metric.infDist_nonneg
  have hdD : d ≤ D := hD_bnd z hz
  have hquot_le : (d / D) ^ N ≤ (d / D) ^ N_loc x :=
    pow_le_pow_of_le_one (div_nonneg hd0 hD_pos.le) ((div_le_one hD_pos).mpr hdD)
      (Finset.le_sup hx_s)
  have hc_le : c ≤ c_adj x := Finset.inf'_le c_adj hx_s
  calc c * d ^ N
      ≤ c_adj x * d ^ N := mul_le_mul_of_nonneg_right hc_le (pow_nonneg hd0 N)
    _ = c_loc x * D ^ N_loc x * (d / D) ^ N := by
        dsimp only [c_adj]
        rw [div_pow]
        field_simp [hD_pos.ne']
    _ ≤ c_loc x * D ^ N_loc x * (d / D) ^ N_loc x :=
        mul_le_mul_of_nonneg_left hquot_le (by have := hc_loc x; positivity)
    _ = c_loc x * d ^ N_loc x := by
        rw [div_pow]
        have hDN_ne : D ^ N_loc x ≠ 0 := pow_ne_zero _ hD_pos.ne'
        field_simp [hDN_ne]
    _ ≤ |F z| := hbnd_loc x z hz hz_ball

end CompactLojasiewicz

/-! ### Fixed-`ζ` and Uniform-in-`ζ` Boundary-Product Bounds for Rational Inner Functions -/

section RifBounds

/-- If a nonempty set `Z ⊆ ℂ × ℂ` avoids the open unit bidisc `Complex.bidisc`, then every point
`z ∈ Complex.bidisc` satisfies `(1 / 2) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ≤ infDist z Z`. -/
private lemma half_boundaryProd_le_infDist {Z : Set (ℂ × ℂ)}
    (hZ_ne : Z.Nonempty) (hZ_disj : Z ∩ Complex.bidisc = ∅)
    {z : ℂ × ℂ} (hz : z ∈ Complex.bidisc) :
    (1 / 2 : ℝ) * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ≤ Metric.infDist z Z := by
  rw [Complex.mem_bidisc_iff] at hz
  obtain ⟨hz1, hz2⟩ := hz
  have hmin_dist : min (1 - ‖z.1‖) (1 - ‖z.2‖) ≤ Metric.infDist z Z := by
    have : Nonempty Z := hZ_ne.to_subtype
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun ⟨w, hw⟩ ↦ ?_
    have hw_not : w ∉ Complex.bidisc := fun hwb ↦
      Set.eq_empty_iff_forall_notMem.mp hZ_disj w ⟨hw, hwb⟩
    rw [Complex.mem_bidisc_iff, not_and_or, not_lt, not_lt] at hw_not
    rcases hw_not with hw1 | hw2
    · calc min (1 - ‖z.1‖) (1 - ‖z.2‖)
          ≤ 1 - ‖z.1‖ := min_le_left _ _
        _ ≤ ‖w.1‖ - ‖z.1‖ := by linarith
        _ ≤ ‖w.1 - z.1‖ := norm_sub_norm_le w.1 z.1
        _ = dist z.1 w.1 := by rw [dist_comm, dist_eq_norm]
        _ ≤ dist z w := le_max_left _ _
    · calc min (1 - ‖z.1‖) (1 - ‖z.2‖)
          ≤ 1 - ‖z.2‖ := min_le_right _ _
        _ ≤ ‖w.2‖ - ‖z.2‖ := by linarith
        _ ≤ ‖w.2 - z.2‖ := norm_sub_norm_le w.2 z.2
        _ = dist z.2 w.2 := by rw [dist_comm, dist_eq_norm]
        _ ≤ dist z w := le_max_right _ _
  have hprod_le_min : (1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2) ≤
      min (1 - ‖z.1‖ ^ 2) (1 - ‖z.2‖ ^ 2) := by
    have h1_pos : 0 ≤ 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1]
    have h2_pos : 0 ≤ 1 - ‖z.2‖ ^ 2 := by nlinarith [norm_nonneg z.2]
    have h1_le1 : 1 - ‖z.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z.1]
    have h2_le1 : 1 - ‖z.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z.2]
    exact le_min (by nlinarith) (by nlinarith)
  have hmin_sq : (1 / 2 : ℝ) * min (1 - ‖z.1‖ ^ 2) (1 - ‖z.2‖ ^ 2) ≤
      min (1 - ‖z.1‖) (1 - ‖z.2‖) := by
    refine le_min ?_ ?_
    · calc (1 / 2 : ℝ) * min (1 - ‖z.1‖ ^ 2) (1 - ‖z.2‖ ^ 2)
          ≤ (1 / 2 : ℝ) * (1 - ‖z.1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ 1 - ‖z.1‖ := by nlinarith [norm_nonneg z.1]
    · calc (1 / 2 : ℝ) * min (1 - ‖z.1‖ ^ 2) (1 - ‖z.2‖ ^ 2)
          ≤ (1 / 2 : ℝ) * (1 - ‖z.2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ ≤ 1 - ‖z.2‖ := by nlinarith [norm_nonneg z.2]
  exact (mul_le_mul_of_nonneg_left hprod_le_min (by positivity)).trans (hmin_sq.trans hmin_dist)

/-- Positive upper bound `M ≥ 1` for `‖evalPair p z‖` on `closure Complex.bidisc`. -/
private lemma exists_upper_bound_evalPair_on_closure_bidisc (p : MvPolynomial (Fin 2) ℂ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ∈ closure Complex.bidisc, ‖evalPair p z‖ ≤ M := by
  have hK : IsCompact (closure Complex.bidisc) := by
    rw [Complex.closure_bidisc]
    exact (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have h0_mem : ((0 : ℂ), (0 : ℂ)) ∈ closure Complex.bidisc := by
    rw [Complex.mem_closure_bidisc_iff]
    simp
  obtain ⟨z_max, _, hz_max⟩ := hK.exists_isMaxOn ⟨(0, 0), h0_mem⟩
    (continuous_norm.comp (continuous_evalPair p)).continuousOn
  exact ⟨max 1 ‖evalPair p z_max‖, le_max_left _ _,
    fun z hz ↦ (hz_max hz).trans (le_max_right _ _)⟩

/-- **Fixed-`ζ` Łojasiewicz boundary-product lower bound**: if `p` is stable on `Complex.bidisc`
and the level zero set `zeroSet (levelPoly p ζ)` is nonempty and disjoint from `Complex.bidisc`,
then there exist `q > 0` and `c > 0` such that
`c * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ q ≤ ‖rifFun p z - ζ‖` on `Complex.bidisc`. -/
theorem exists_rifFun_sub_zeta_lower {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p) {ζ : ℂ}
    (hZ_ne : (zeroSet (levelPoly p ζ)).Nonempty)
    (hZ_disj : zeroSet (levelPoly p ζ) ∩ Complex.bidisc = ∅) :
    ∃ q : ℝ, 0 < q ∧ ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ Complex.bidisc,
        c * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ q ≤ ‖rifFun p z - ζ‖ := by
  have hK : IsCompact (closure Complex.bidisc) := by
    rw [Complex.closure_bidisc]
    exact (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  let F : ℂ × ℂ → ℝ := fun z ↦ ‖evalPair (levelPoly p ζ) z‖ ^ 2
  have hZ_eq : {w : ℂ × ℂ | F w = 0} = zeroSet (levelPoly p ζ) := by
    ext w
    simp [F]
  have hFZ_ne : {w : ℂ × ℂ | F w = 0}.Nonempty := hZ_eq.symm ▸ hZ_ne
  obtain ⟨N, c₀, hN, hc₀, hLoj⟩ := exists_lojasiewicz_on_compact hK
    (fun z _ ↦ analyticAt_norm_evalPair_sq (levelPoly p ζ) z) hFZ_ne
  obtain ⟨M, hM1, hM_bnd⟩ := exists_upper_bound_evalPair_on_closure_bidisc p
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  set q : ℝ := (N : ℝ) / 2
  have hq : 0 < q := by
    dsimp only [q]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr ( by omega )
    linarith
  set c : ℝ := Real.sqrt c₀ / (M * (2 : ℝ) ^ q)
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨q, hq, c, hc, fun z hz ↦ ?_⟩
  have hz_cl : z ∈ closure Complex.bidisc := subset_closure hz
  have hpz : evalPair p z ≠ 0 := (isStableOnBidisc_def p).mp hp z hz
  have hrif_sub : rifFun p z - ζ = evalPair (levelPoly p ζ) z / evalPair p z := by
    rw [rifFun_def, div_sub' hpz, evalPair_levelPoly]
    ring_nf
  set d : ℝ := Metric.infDist z (zeroSet (levelPoly p ζ))
  have hd0 : 0 ≤ d := Metric.infDist_nonneg
  have hLoj_z : c₀ * d ^ N ≤ ‖evalPair (levelPoly p ζ) z‖ ^ 2 := by
    have h := hLoj z hz_cl
    rw [hZ_eq] at h
    simpa [F, abs_of_nonneg (sq_nonneg (‖evalPair (levelPoly p ζ) z‖))] using h
  have hsqrt_z : Real.sqrt c₀ * d ^ q ≤ ‖evalPair (levelPoly p ζ) z‖ := by
    have h1 := Real.sqrt_le_sqrt hLoj_z
    rw [Real.sqrt_mul hc₀.le, Real.sqrt_sq (norm_nonneg _)] at h1
    have hd_sqrt : Real.sqrt (d ^ N) = d ^ q := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast d N, ← Real.rpow_mul hd0]
      dsimp only [q]
      ring_nf
    rwa [hd_sqrt] at h1
  set u : ℝ := (1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)
  have hu0 : 0 < u := by
    rw [Complex.mem_bidisc_iff] at hz
    have h1 : 0 < 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1, hz.1]
    have h2 : 0 < 1 - ‖z.2‖ ^ 2 := by nlinarith [norm_nonneg z.2, hz.2]
    exact mul_pos h1 h2
  have hu_le_d : (1 / 2 : ℝ) * u ≤ d := half_boundaryProd_le_infDist hZ_ne hZ_disj hz
  have hu_pow : u ^ q / (2 : ℝ) ^ q ≤ d ^ q := by
    have h1 := Real.rpow_le_rpow (by positivity) hu_le_d hq.le
    have h2 : ((1 / 2 : ℝ) * u) ^ q = u ^ q / (2 : ℝ) ^ q := by
      rw [show (1 / 2 : ℝ) * u = u / 2 by ring, Real.div_rpow hu0.le zero_le_two]
    rwa [h2] at h1
  calc c * u ^ q
      = (Real.sqrt c₀ * (u ^ q / (2 : ℝ) ^ q)) / M := by
        dsimp only [c]
        field_simp [hM_pos.ne', (Real.rpow_pos_of_pos zero_lt_two q).ne']
    _ ≤ (Real.sqrt c₀ * d ^ q) / M :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu_pow (Real.sqrt_nonneg _)) hM_pos.le
    _ ≤ ‖evalPair (levelPoly p ζ) z‖ / M :=
        div_le_div_of_nonneg_right hsqrt_z hM_pos.le
    _ ≤ ‖evalPair (levelPoly p ζ) z‖ / ‖evalPair p z‖ :=
        div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr hpz) (hM_bnd z hz_cl)
    _ = ‖rifFun p z - ζ‖ := by rw [hrif_sub, norm_div]

/-- Set-inclusion consequence of a boundary-product lower bound: if
`c * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ q ≤ ‖rifFun p z - ζ‖` on `Complex.bidisc` with
`q > 0` and `c > 0`, then for every `δ : ℝ`, the preimage sublevel
`{z ∈ Complex.bidisc | ‖rifFun p z - ζ‖ < δ}` lies inside
`boundaryProdSublevel ((c⁻¹ * δ) ^ (1 / q))`. -/
theorem rifFun_sublevel_subset_boundaryProdSublevel {p : MvPolynomial (Fin 2) ℂ}
    {ζ : ℂ} {q c : ℝ} (hq : 0 < q) (hc : 0 < c) (δ : ℝ)
    (hlow : ∀ z ∈ Complex.bidisc,
      c * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ q ≤ ‖rifFun p z - ζ‖) :
    {z ∈ Complex.bidisc | ‖rifFun p z - ζ‖ < δ} ⊆
      boundaryProdSublevel ((c⁻¹ * δ) ^ (1 / q)) := by
  rintro z ⟨hz, hlt⟩
  have hz' := Complex.mem_bidisc_iff.mp hz
  set u : ℝ := (1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)
  have hu0 : 0 < u := by
    have h1 : 0 < 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1, hz'.1]
    have h2 : 0 < 1 - ‖z.2‖ ^ 2 := by nlinarith [norm_nonneg z.2, hz'.2]
    exact mul_pos h1 h2
  have hcu : c * u ^ q ≤ δ := (hlow z hz).trans hlt.le
  have huq : u ^ q ≤ c⁻¹ * δ := by
    calc u ^ q = c⁻¹ * (c * u ^ q) := (inv_mul_cancel_left₀ hc.ne' _).symm
      _ ≤ c⁻¹ * δ := mul_le_mul_of_nonneg_left hcu (by positivity)
  have hu_le : u ≤ (c⁻¹ * δ) ^ (1 / q) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hu0.le q) huq (by positivity : 0 ≤ 1 / q)
    rwa [← Real.rpow_mul hu0.le, mul_one_div_cancel hq.ne', Real.rpow_one] at h1
  exact mem_boundaryProdSublevel_iff.mpr ⟨hz'.1, hz'.2, hu_le⟩

/-- **Fixed-`ζ` weighted Bergman preimage volume bound**: under the hypotheses of
`exists_rifFun_sub_zeta_lower`, for every `β > 0` there exist `q > 0`, `C > 0`, and
`δ₀ ∈ (0, 1)` such that for all `δ ∈ (0, δ₀]`,
`(weightedBidiscMeasure β).real {z ∈ bidisc | ‖rifFun p z - ζ‖ < δ} ≤
  C * (δ ^ ((β + 1) / q) * log (1 / δ))`. -/
theorem exists_rifFun_preimage_volume_log_bound {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p) {ζ : ℂ}
    (hZ_ne : (zeroSet (levelPoly p ζ)).Nonempty)
    (hZ_disj : zeroSet (levelPoly p ζ) ∩ Complex.bidisc = ∅)
    (β : ℝ) (hβ : 0 < β) :
    ∃ q : ℝ, 0 < q ∧ ∃ C : ℝ, 0 < C ∧ ∃ δ₀ ∈ Ioo (0 : ℝ) 1,
      ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        (Complex.weightedBidiscMeasure β).real
          {z ∈ Complex.bidisc | ‖rifFun p z - ζ‖ < δ} ≤
          C * (δ ^ ((β + 1) / q) * Real.log (1 / δ)) := by
  have : Fact (-1 < β) := ⟨by linarith⟩
  obtain ⟨q, hq, c, hc, hlow⟩ := exists_rifFun_sub_zeta_lower hp hZ_ne hZ_disj
  set δ₀ : ℝ := min (1 / 2) (c / 2)
  have hδ₀0 : 0 < δ₀ := lt_min (by norm_num) (half_pos hc)
  have hδ₀1 : δ₀ < 1 := (min_le_left (1 / 2 : ℝ) (c / 2)).trans_lt (by norm_num)
  set t₀ : ℝ := (1 / 2 : ℝ) ^ (1 / q)
  have ht₀0 : 0 < t₀ := Real.rpow_pos_of_pos (by norm_num) (1 / q)
  have ht₀1 : t₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  obtain ⟨_, c₂, _, hc₂, hvol⟩ := lemma_vollema_on_Ioc β ht₀0 ht₀1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set L : ℝ := |Real.log c| / Real.log 2 + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  set C : ℝ := c₂ * (c⁻¹) ^ ((β + 1) / q) * (1 / q) * L
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨q, hq, C, hC, δ₀, ⟨hδ₀0, hδ₀1⟩, fun δ ⟨hδ0, hδ_le⟩ ↦ ?_⟩
  have hδ_half : δ ≤ 1 / 2 := hδ_le.trans (min_le_left _ _)
  have hδ_chalf : δ ≤ c / 2 := hδ_le.trans (min_le_right _ _)
  have hcδ_pos : 0 < c⁻¹ * δ := by positivity
  have hcδ_half : c⁻¹ * δ ≤ 1 / 2 := by
    calc c⁻¹ * δ ≤ c⁻¹ * (c / 2) := mul_le_mul_of_nonneg_left hδ_chalf (by positivity)
      _ = 1 / 2 := by field_simp [hc.ne']
  set t : ℝ := (c⁻¹ * δ) ^ (1 / q)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hcδ_pos (1 / q)
  have ht_le : t ≤ t₀ := Real.rpow_le_rpow hcδ_pos.le hcδ_half (by positivity)
  have hsub := rifFun_sublevel_subset_boundaryProdSublevel hq hc δ hlow
  have hmono : (Complex.weightedBidiscMeasure β).real
        {z ∈ Complex.bidisc | ‖rifFun p z - ζ‖ < δ} ≤
      (Complex.weightedBidiscMeasure β).real (boundaryProdSublevel t) :=
    measureReal_mono hsub (measure_ne_top _ _)
  have ht_vol : (Complex.weightedBidiscMeasure β).real (boundaryProdSublevel t) ≤
      c₂ * (t ^ (β + 1) * Real.log (1 / t)) := (hvol t ⟨ht0, ht_le⟩).2
  have ht_pow : t ^ (β + 1) = (c⁻¹) ^ ((β + 1) / q) * δ ^ ((β + 1) / q) := by
    dsimp only [t]
    rw [← Real.rpow_mul hcδ_pos.le, show 1 / q * (β + 1) = (β + 1) / q by ring,
      Real.mul_rpow (inv_nonneg.mpr hc.le) hδ0.le]
  have hlog_t : Real.log (1 / t) = (1 / q) * (Real.log c + Real.log (1 / δ)) := by
    have hδ_inv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    have ht_inv : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
    dsimp only [t] at ht_inv ⊢
    rw [ht_inv, Real.log_rpow hcδ_pos, Real.log_mul (inv_ne_zero hc.ne') hδ0.ne',
      Real.log_inv, hδ_inv]
    ring
  have h2_le_invδ : 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hlog2_le : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log zero_lt_two h2_le_invδ
  have hlog_c_le : Real.log c + Real.log (1 / δ) ≤ L * Real.log (1 / δ) := by
    have h1 : 1 ≤ Real.log (1 / δ) / Real.log 2 := (one_le_div hlog2).mpr hlog2_le
    have h2 : Real.log c ≤ (|Real.log c| / Real.log 2) * Real.log (1 / δ) := by
      calc Real.log c ≤ |Real.log c| * 1 := by linarith [le_abs_self (Real.log c)]
        _ ≤ |Real.log c| * (Real.log (1 / δ) / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (|Real.log c| / Real.log 2) * Real.log (1 / δ) := by ring
    dsimp only [L]
    linarith
  have hlog_t_le : Real.log (1 / t) ≤ (1 / q) * (L * Real.log (1 / δ)) := by
    rw [hlog_t]
    exact mul_le_mul_of_nonneg_left hlog_c_le (by positivity)
  refine hmono.trans (ht_vol.trans ?_)
  rw [ht_pow]
  calc c₂ * (((c⁻¹) ^ ((β + 1) / q) * δ ^ ((β + 1) / q)) * Real.log (1 / t))
      ≤ c₂ * (((c⁻¹) ^ ((β + 1) / q) * δ ^ ((β + 1) / q)) *
          ((1 / q) * (L * Real.log (1 / δ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hc₂.le
        exact mul_le_mul_of_nonneg_left hlog_t_le (by positivity)
    _ = C * (δ ^ ((β + 1) / q) * Real.log (1 / δ)) := by dsimp only [C]; ring

/-- **Uniform-in-`ζ ∈ 𝕋` Łojasiewicz boundary-product lower bound**: if `p` is stable on
`Complex.bidisc` and `rifFun p` maps `Complex.bidisc` into the open unit disk `ball 0 1`, then
there exist `q > 0` and `c > 0` (independent of `ζ`) such that for every `ζ : ℂ` with `‖ζ‖ = 1`
and every `z ∈ Complex.bidisc`,
`c * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ q ≤ ‖rifFun p z - ζ‖`. -/
theorem exists_uniform_rifFun_sub_torus_lower {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsStableOnBidisc p)
    (hmaps : MapsTo (rifFun p) Complex.bidisc (Metric.ball (0 : ℂ) 1)) :
    ∃ q : ℝ, 0 < q ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ z ∈ Complex.bidisc,
        c * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ q ≤ ‖rifFun p z - ζ‖ := by
  have hK : IsCompact (closure Complex.bidisc) := by
    rw [Complex.closure_bidisc]
    exact (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  let F : ℂ × ℂ → ℝ := fun z ↦ ‖evalPair p z‖ ^ 2 - ‖evalPair (reflectPoly p) z‖ ^ 2
  have h11_mem : ((1 : ℂ), (1 : ℂ)) ∈ Complex.distinguishedBoundary := by
    rw [Complex.mem_distinguishedBoundary_iff]
    simp
  have hF11 : F (1, 1) = 0 := by
    dsimp only [F]
    rw [norm_evalPair_reflectPoly_of_mem_distinguishedBoundary p h11_mem, sub_self]
  have hZ_ne : {w : ℂ × ℂ | F w = 0}.Nonempty := ⟨(1, 1), hF11⟩
  have hF_pos : ∀ z ∈ Complex.bidisc, 0 < F z := fun z hz ↦ by
    have hpz : evalPair p z ≠ 0 := (isStableOnBidisc_def p).mp hp z hz
    have hlt1 : ‖rifFun p z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
    rw [rifFun_def, norm_div, div_lt_one (norm_pos_iff.mpr hpz)] at hlt1
    have hsq : ‖evalPair (reflectPoly p) z‖ ^ 2 < ‖evalPair p z‖ ^ 2 :=
      pow_lt_pow_left₀ hlt1 (norm_nonneg _) two_ne_zero
    dsimp only [F]
    linarith
  have hZ_disj : {w : ℂ × ℂ | F w = 0} ∩ Complex.bidisc = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hFz hz
    exact (hF_pos z hz).ne' hFz
  obtain ⟨N, c₀, hN, hc₀, hLoj⟩ := exists_lojasiewicz_on_compact hK
    (fun z _ ↦ analyticAt_norm_sq_sub_norm_sq p (reflectPoly p) z) hZ_ne
  obtain ⟨M, hM1, hM_bnd⟩ := exists_upper_bound_evalPair_on_closure_bidisc p
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  set q : ℝ := (N : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (by omega)
  set c : ℝ := c₀ / (2 * M ^ 2 * (2 : ℝ) ^ N)
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨q, hq, c, hc, fun ζ hζ z hz ↦ ?_⟩
  have hz_cl : z ∈ closure Complex.bidisc := subset_closure hz
  have hpz : evalPair p z ≠ 0 := (isStableOnBidisc_def p).mp hp z hz
  have hpz_pos : 0 < ‖evalPair p z‖ := norm_pos_iff.mpr hpz
  have hFz_pos : 0 < F z := hF_pos z hz
  have hlt1 : ‖rifFun p z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
  have hrefl_lt : ‖evalPair (reflectPoly p) z‖ < ‖evalPair p z‖ := by
    rwa [rifFun_def, norm_div, div_lt_one hpz_pos] at hlt1
  have hpz_M : ‖evalPair p z‖ ≤ M := hM_bnd z hz_cl
  have hsum_pos : 0 < ‖evalPair p z‖ + ‖evalPair (reflectPoly p) z‖ :=
    add_pos_of_pos_of_nonneg hpz_pos (norm_nonneg _)
  have hdenom_pos : 0 < ‖evalPair p z‖ * (‖evalPair p z‖ + ‖evalPair (reflectPoly p) z‖) :=
    mul_pos hpz_pos hsum_pos
  have hdenom_le : ‖evalPair p z‖ * (‖evalPair p z‖ + ‖evalPair (reflectPoly p) z‖) ≤
      2 * M ^ 2 := by
    have hsum_le : ‖evalPair p z‖ + ‖evalPair (reflectPoly p) z‖ ≤ 2 * M := by linarith
    calc ‖evalPair p z‖ * (‖evalPair p z‖ + ‖evalPair (reflectPoly p) z‖)
        ≤ M * (2 * M) := mul_le_mul hpz_M hsum_le hsum_pos.le hM_pos.le
      _ = 2 * M ^ 2 := by ring
  set u : ℝ := (1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)
  have hu0 : 0 < u := by
    rw [Complex.mem_bidisc_iff] at hz
    have h1 : 0 < 1 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1, hz.1]
    have h2 : 0 < 1 - ‖z.2‖ ^ 2 := by nlinarith [norm_nonneg z.2, hz.2]
    exact mul_pos h1 h2
  have hu_le_d : (1 / 2 : ℝ) * u ≤ Metric.infDist z {w : ℂ × ℂ | F w = 0} :=
    half_boundaryProd_le_infDist hZ_ne hZ_disj hz
  have hu_pow : u ^ N / (2 : ℝ) ^ N ≤ Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ N := by
    have h1 := pow_le_pow_left₀ (by positivity) hu_le_d N
    have h2 : ((1 / 2 : ℝ) * u) ^ N = u ^ N / (2 : ℝ) ^ N := by
      rw [show (1 / 2 : ℝ) * u = u / 2 by ring, div_pow]
    rwa [h2] at h1
  have hLoj_z : c₀ * Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ N ≤ F z := by
    have h := hLoj z hz_cl
    change c₀ * Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ N ≤ |F z| at h
    rwa [abs_of_pos hFz_pos] at h
  have hdiff_id :
      F z / (‖evalPair p z‖ * (‖evalPair p z‖ + ‖evalPair (reflectPoly p) z‖)) =
        1 - ‖rifFun p z‖ := by
    dsimp only [F]
    rw [rifFun_def, norm_div]
    field_simp [hpz_pos.ne', hsum_pos.ne']
    ring
  have htri : 1 - ‖rifFun p z‖ ≤ ‖rifFun p z - ζ‖ := by
    calc 1 - ‖rifFun p z‖
        = ‖ζ‖ - ‖rifFun p z‖ := by rw [hζ]
      _ ≤ ‖ζ - rifFun p z‖ := norm_sub_norm_le ζ (rifFun p z)
      _ = ‖rifFun p z - ζ‖ := norm_sub_rev ζ (rifFun p z)
  have hu_rpow : u ^ q = u ^ N := Real.rpow_natCast u N
  calc c * u ^ q
      = (c₀ * (u ^ N / (2 : ℝ) ^ N)) / (2 * M ^ 2) := by
        rw [hu_rpow]
        dsimp only [c]
        field_simp [hM_pos.ne']
    _ ≤ (c₀ * Metric.infDist z {w : ℂ × ℂ | F w = 0} ^ N) / (2 * M ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu_pow hc₀.le) (by positivity)
    _ ≤ F z / (2 * M ^ 2) := div_le_div_of_nonneg_right hLoj_z (by positivity)
    _ ≤ F z / (‖evalPair p z‖ * (‖evalPair p z‖ + ‖evalPair (reflectPoly p) z‖)) :=
        div_le_div_of_nonneg_left hFz_pos.le hdenom_pos hdenom_le
    _ = 1 - ‖rifFun p z‖ := hdiff_id
    _ ≤ ‖rifFun p z - ζ‖ := htri

/-- Uniform set-inclusion corollary of `exists_uniform_rifFun_sub_torus_lower`: for every
unimodular `ζ : ℂ` (`‖ζ‖ = 1`) and every `δ : ℝ`, the preimage sublevel
`{z ∈ Complex.bidisc | ‖rifFun p z - ζ‖ < δ}` is contained in
`boundaryProdSublevel ((c⁻¹ * δ) ^ (1 / q))`. -/
theorem rifFun_torus_sublevel_subset_boundaryProdSublevel {p : MvPolynomial (Fin 2) ℂ}
    {q c : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hlow : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ z ∈ Complex.bidisc,
      c * ((1 - ‖z.1‖ ^ 2) * (1 - ‖z.2‖ ^ 2)) ^ q ≤ ‖rifFun p z - ζ‖)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (δ : ℝ) :
    {z ∈ Complex.bidisc | ‖rifFun p z - ζ‖ < δ} ⊆
      boundaryProdSublevel ((c⁻¹ * δ) ^ (1 / q)) :=
  rifFun_sublevel_subset_boundaryProdSublevel hq hc δ (hlow ζ hζ)

end RifBounds

end Papers.arxiv_2509_04366
