module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Baek, "Numerical Fragility in
   Transformers: A Layer-wise Theory for Risk Estimation and Selective Stabilization",
   arXiv:2510.21770 (v2), https://arxiv.org/abs/2510.21770. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic

/-!
# LayerNorm Normalization-Path Forward Error and Stabilizer Monotonicity

LayerNorm normalization-path forward error analysis, exact stabilizer derivative and strict
monotonicity on `(0, ∞)`, and five-stage floating-point rounding propagation.

## Main declarations

- `Papers.arxiv_2510_21770.layerNormPath`, `layerNorm_eq_layerNormPath_add_bias`, `rhoLN`.
- `Papers.arxiv_2510_21770.lnFactor`, `lnFactor_pos`, `hasDerivAt_lnFactor`,
  `deriv_lnFactor_neg`, `strictAntiOn_lnFactor`, `one_div_sqrt_le_lnFactor`,
  `div_rpow_three_halves_le_lnFactor`.
- `Papers.arxiv_2510_21770.diagL2Norm`, `lnAbsMag`, `lnRelCoeff`.
- `Papers.arxiv_2510_21770.layernorm_stage2_centering`, `layernorm_stage3_variance`,
  `layernorm_stage3_rsqrt`, `layernorm_stage4_core`, `layernorm_forward_error_abs`,
  `layernorm_forward_error_rel`, `layernorm_forward_error_of_stages`,
  `exists_nontrivial_layernorm_error`.

## Source correspondence

- `camera_ready.tex` (`arXiv:2510.21770v2`), Section 4.4
  (LayerNorm Forward Error and $\varepsilon$-Regime Structure, lines 371–435), Proposition 1, and
  Appendix A.4 (Proof of Proposition 1, lines 1680–1955).
-/

public section

namespace Papers.arxiv_2510_21770

open scoped Matrix Topology Filter

/-- The $\varepsilon$-dependent LayerNorm normalization path
$Z^{\mathrm{LN}}_\varepsilon(x) := \mathrm{Diag}(\gamma)(x - \mu(x)) /
\sqrt{\sigma^2(x) + \varepsilon}$. -/
noncomputable def layerNormPath {d : ℕ} (eps : ℝ) (γ x : Fin d → ℝ) : Fin d → ℝ :=
  NeuralNetwork.layerNorm eps γ 0 x

/-- Definitional expansion of `layerNormPath`. -/
lemma layerNormPath_def {d : ℕ} (eps : ℝ) (γ x : Fin d → ℝ) :
    layerNormPath eps γ x = NeuralNetwork.layerNorm eps γ 0 x := by rfl

@[simp, grind =]
lemma layerNormPath_apply {d : ℕ} (eps : ℝ) (γ x : Fin d → ℝ) (i : Fin d) :
    layerNormPath eps γ x i =
      γ i * ((x i - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x + eps)) := by
  simp [layerNormPath_def, NeuralNetwork.layerNorm_apply]

/-- Full LayerNorm decomposes as `layerNormPath` plus the affine shift `β`. -/
theorem layerNorm_eq_layerNormPath_add_bias {d : ℕ} (eps : ℝ) (γ β x : Fin d → ℝ) :
    NeuralNetwork.layerNorm eps γ β x = layerNormPath eps γ x + β := by
  ext i; simp [NeuralNetwork.layerNorm_apply, layerNormPath_apply]

/-- Scale-aware $\varepsilon$-dominance indicator
$\rho_{\mathrm{LN}}(\varepsilon) := (\sigma^2(x) / \varepsilon)\,d_{\mathrm{model}}\,u$. -/
noncomputable def rhoLN (d : ℕ) (v eps u : ℝ) : ℝ := (v / eps) * (d : ℝ) * u

@[simp, grind =]
lemma rhoLN_def (d : ℕ) (v eps u : ℝ) : rhoLN d v eps u = (v / eps) * (d : ℝ) * u := by rfl

/-- The $\varepsilon$-dependent LayerNorm error amplification factor
$f_v(\varepsilon) := (\varepsilon + 2v) / (v + \varepsilon)^{3/2}$. -/
noncomputable def lnFactor (v eps : ℝ) : ℝ := (eps + 2 * v) / (v + eps) ^ ((3 : ℝ) / 2)

@[simp, grind =]
lemma lnFactor_def (v eps : ℝ) :
    lnFactor v eps = (eps + 2 * v) / (v + eps) ^ ((3 : ℝ) / 2) := by rfl

/-- For `0 ≤ v` and `0 < eps`, `lnFactor v eps` is strictly positive. -/
theorem lnFactor_pos {v eps : ℝ} (hv : 0 ≤ v) (heps : 0 < eps) : 0 < lnFactor v eps := by
  rw [lnFactor_def]; exact div_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)

/-- Exact derivative of $f_v(\varepsilon) = (\varepsilon + 2v)/(v + \varepsilon)^{3/2}$ for
$\varepsilon > 0$ and $v \ge 0$. -/
theorem hasDerivAt_lnFactor {v eps : ℝ} (hv : 0 ≤ v) (heps : 0 < eps) :
    HasDerivAt (lnFactor v) (-(eps + 4 * v) / (2 * (v + eps) ^ ((5 : ℝ) / 2))) eps := by
  have hve : 0 < v + eps := by linarith
  have hnum : HasDerivAt (fun ε : ℝ ↦ ε + 2 * v) 1 eps := (hasDerivAt_id eps).add_const (2 * v)
  have hbase : HasDerivAt (fun ε : ℝ ↦ v + ε) 1 eps := by
    simpa using (hasDerivAt_id eps).const_add v
  have hden : HasDerivAt (fun ε : ℝ ↦ (v + ε) ^ ((3 : ℝ) / 2))
      (1 * ((3 : ℝ) / 2) * (v + eps) ^ ((3 : ℝ) / 2 - 1)) eps :=
    hbase.rpow_const (Or.inl hve.ne')
  have hquot : HasDerivAt (lnFactor v) _ eps := hnum.div hden (Real.rpow_pos_of_pos hve _).ne'
  convert hquot using 1
  have hp1 : (v + eps) ^ ((3 : ℝ) / 2 - 1) = (v + eps) ^ ((1 : ℝ) / 2) := by norm_num
  have hp32 : (v + eps) ^ ((3 : ℝ) / 2) = (v + eps) * (v + eps) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hve.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]; norm_num
  have hp3 : ((v + eps) ^ ((3 : ℝ) / 2)) ^ 2 =
      (v + eps) ^ ((5 : ℝ) / 2) * (v + eps) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((v + eps) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hve.le,
      ← Real.rpow_add hve]; norm_num
  rw [hp1, hp3, hp32]
  field_simp [(Real.rpow_pos_of_pos hve ((5 : ℝ) / 2)).ne',
    (Real.rpow_pos_of_pos hve ((1 : ℝ) / 2)).ne']
  ring

/-- For `0 ≤ v` and `0 < eps`, the derivative expression for `lnFactor v` at `eps` is negative. -/
theorem deriv_lnFactor_neg {v eps : ℝ} (hv : 0 ≤ v) (heps : 0 < eps) :
    -(eps + 4 * v) / (2 * (v + eps) ^ ((5 : ℝ) / 2)) < 0 :=
  div_neg_of_neg_of_pos (by linarith)
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _))

/-- For every fixed variance `v ≥ 0`, `lnFactor v` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_lnFactor {v : ℝ} (hv : 0 ≤ v) :
    StrictAntiOn (lnFactor v) (Set.Ioi (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (fun _ heps ↦ (hasDerivAt_lnFactor hv heps).continuousAt.continuousWithinAt) fun eps heps ↦ ?_
  rw [interior_Ioi] at heps; rw [(hasDerivAt_lnFactor hv heps).deriv]
  exact deriv_lnFactor_neg hv heps

/-- For `0 ≤ v` and `0 < eps`, `1 / √(v + eps) ≤ lnFactor v eps`. -/
theorem one_div_sqrt_le_lnFactor {v eps : ℝ} (hv : 0 ≤ v) (heps : 0 < eps) :
    1 / Real.sqrt (v + eps) ≤ lnFactor v eps := by
  have hve : 0 < v + eps := by linarith
  have hsplit : (v + eps) ^ ((3 : ℝ) / 2) = (v + eps) * Real.sqrt (v + eps) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hve.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  rw [lnFactor_def, hsplit, div_le_div_iff₀ (Real.sqrt_pos.mpr hve)
    (mul_pos hve (Real.sqrt_pos.mpr hve))]
  nlinarith [Real.sqrt_pos.mpr hve]

/-- For `0 ≤ v` and `0 < eps`, `v / (v + eps) ^ (3 / 2) ≤ lnFactor v eps`. -/
theorem div_rpow_three_halves_le_lnFactor {v eps : ℝ} (hv : 0 ≤ v) (heps : 0 < eps) :
    v / (v + eps) ^ ((3 : ℝ) / 2) ≤ lnFactor v eps := by
  rw [lnFactor_def]
  exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)

/-- Euclidean spectral norm `‖Diag(γ)‖₂` of the diagonal gain matrix. -/
noncomputable def diagL2Norm {d : ℕ} (γ : Fin d → ℝ) : ℝ := Matrix.l2OpNorm (Matrix.diagonal γ)

@[simp, grind =]
lemma diagL2Norm_def {d : ℕ} (γ : Fin d → ℝ) :
    diagL2Norm γ = Matrix.l2OpNorm (Matrix.diagonal γ) := by rfl

/-- `diagL2Norm γ` is nonnegative. -/
lemma diagL2Norm_nonneg {d : ℕ} (γ : Fin d → ℝ) : 0 ≤ diagL2Norm γ := Matrix.l2OpNorm_nonneg _

/-- Entrywise multiplication by `γ` in `ℓ²` is bounded by `diagL2Norm γ`. -/
theorem norm_toLp_mul_le_diagL2Norm {d : ℕ} (γ y : Fin d → ℝ) :
    ‖WithLp.toLp 2 (fun i ↦ γ i * y i)‖ ≤ diagL2Norm γ * ‖WithLp.toLp 2 y‖ := by
  have hvec : WithLp.toLp 2 (fun i ↦ γ i * y i) =
      Matrix.toEuclideanRectCLM (Matrix.diagonal γ) (WithLp.toLp 2 y) := by
    ext i; change γ i * y i = (Matrix.diagonal γ *ᵥ y) i; simp [Matrix.mulVec_diagonal]
  rw [hvec, diagL2Norm_def, Matrix.l2OpNorm_def]
  exact (Matrix.toEuclideanRectCLM (Matrix.diagonal γ)).le_opNorm (WithLp.toLp 2 y)

/-- First-order LayerNorm normalization-path absolute forward error magnitude
$M_{\mathrm{LN}}(x, \varepsilon) := \|\mathrm{Diag}(\gamma)\|_2 f_{\sigma^2(x)}(\varepsilon)
a_{\mathrm{LN}} \|x\|_2$. -/
noncomputable def lnAbsMag (d : ℕ) (γ x : Fin d → ℝ) (eps a_ln : ℝ) : ℝ :=
  diagL2Norm γ * lnFactor (NeuralNetwork.coordVar x) eps * (a_ln * ‖WithLp.toLp 2 x‖)

@[simp, grind =]
lemma lnAbsMag_def (d : ℕ) (γ x : Fin d → ℝ) (eps a_ln : ℝ) :
    lnAbsMag d γ x eps a_ln =
      diagL2Norm γ * lnFactor (NeuralNetwork.coordVar x) eps * (a_ln * ‖WithLp.toLp 2 x‖) := by
  rfl

/-- First-order LayerNorm normalization-path relative forward error coefficient
$C_{\mathrm{LN}}(x, \varepsilon) := M_{\mathrm{LN}}(x, \varepsilon) /
\|Z^{\mathrm{LN}}_\varepsilon(x)\|_2$. -/
noncomputable def lnRelCoeff (d : ℕ) (γ x : Fin d → ℝ) (eps a_ln : ℝ) : ℝ :=
  lnAbsMag d γ x eps a_ln / ‖WithLp.toLp 2 (layerNormPath eps γ x)‖

@[simp, grind =]
lemma lnRelCoeff_def (d : ℕ) (γ x : Fin d → ℝ) (eps a_ln : ℝ) :
    lnRelCoeff d γ x eps a_ln =
      lnAbsMag d γ x eps a_ln / ‖WithLp.toLp 2 (layerNormPath eps γ x)‖ := by rfl

/-- Cauchy–Schwarz bound `|μ(x)| ≤ ‖x‖₂ / √d` on the coordinate mean. -/
theorem abs_coordMean_le_norm_div_sqrt {d : ℕ} (x : Fin d → ℝ) :
    |NeuralNetwork.coordMean x| ≤ ‖WithLp.toLp 2 x‖ / Real.sqrt d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hcs : (∑ i : Fin d, x i) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, x i ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ ↦ (1 : ℝ)) x
    have hnorm_sq : ∑ i : Fin d, x i ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, sq_abs]
    rw [NeuralNetwork.coordMean_def, abs_div, Nat.abs_cast,
      div_le_div_iff₀ hd_pos (Real.sqrt_pos.mpr hd_pos)]
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    calc
      (|∑ i : Fin d, x i| * Real.sqrt d) ^ 2
          = (∑ i : Fin d, x i) ^ 2 * d := by rw [mul_pow, sq_abs, Real.sq_sqrt hd_pos.le]
      _ ≤ ((d : ℝ) * ∑ i : Fin d, x i ^ 2) * d := by gcongr
      _ = (‖WithLp.toLp 2 x‖ * d) ^ 2 := by rw [hnorm_sq]; ring

/-- Centered-vector Euclidean norm identity `‖x - μ(x)1‖₂ = √d * √(σ²(x))`. -/
theorem norm_toLp_sub_coordMean_eq {d : ℕ} (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 (fun i ↦ x i - NeuralNetwork.coordMean x)‖ =
      Real.sqrt d * Real.sqrt (NeuralNetwork.coordVar x) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
    Real.sq_sqrt (NeuralNetwork.coordVar_nonneg x)]
  simp only [Real.norm_eq_abs, sq_abs]; exact NeuralNetwork.sum_sq_sub_coordMean_eq x

/-- Centered-vector Euclidean norm contraction `‖x - μ(x)1‖₂ ≤ ‖x‖₂`. -/
theorem norm_toLp_sub_coordMean_le {d : ℕ} (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 (fun i ↦ x i - NeuralNetwork.coordMean x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hsum : ∑ i : Fin d, x i = (d : ℝ) * NeuralNetwork.coordMean x := by
      rw [NeuralNetwork.coordMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
    have hid : ∑ i : Fin d, (x i - NeuralNetwork.coordMean x) ^ 2 =
        ∑ i : Fin d, x i ^ 2 - (d : ℝ) * NeuralNetwork.coordMean x ^ 2 := by
      calc
        ∑ i : Fin d, (x i - NeuralNetwork.coordMean x) ^ 2
            = ∑ i : Fin d, (x i ^ 2 - 2 * NeuralNetwork.coordMean x * x i +
                NeuralNetwork.coordMean x ^ 2) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ i : Fin d, x i ^ 2) - 2 * NeuralNetwork.coordMean x * (∑ i : Fin d, x i) +
              (d : ℝ) * NeuralNetwork.coordMean x ^ 2 := by
              simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = ∑ i : Fin d, x i ^ 2 - (d : ℝ) * NeuralNetwork.coordMean x ^ 2 := by rw [hsum]; ring
    rw [hid]; nlinarith [sq_nonneg (NeuralNetwork.coordMean x), (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- Euclidean norm of the unscaled normalized core `(x - μ(x)1) / √(σ²(x) + eps)`. -/
theorem norm_toLp_normCore_eq {d : ℕ} {eps : ℝ} (heps : 0 < eps) (x : Fin d → ℝ) :
    ‖WithLp.toLp 2
        (fun i ↦ (x i - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x + eps))‖ =
      ‖WithLp.toLp 2 (fun i ↦ x i - NeuralNetwork.coordMean x)‖ /
        Real.sqrt (NeuralNetwork.coordVar x + eps) := by
  have hpos := Real.sqrt_pos.mpr (NeuralNetwork.coordVar_add_pos x heps)
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, div_pow, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]

private lemma isBigO_const_mul_sq (c : ℝ) :
    (fun u : ℝ ↦ c * u ^ 2) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 :=
  (Asymptotics.isBigO_refl (fun u : ℝ ↦ u ^ 2) (𝓝[≥] (0 : ℝ))).const_mul_left c

private lemma mem_Icc_zero_one_nhdsWithin : Set.Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := by
  rw [mem_nhdsWithin]
  exact ⟨Set.Iio (1 : ℝ), isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩

private lemma isBigO_mul_self_of_isBigO_sq {R : ℝ → ℝ}
    (hR : R =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    (fun u : ℝ ↦ u * R u) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rw [Asymptotics.isBigO_iff] at hR ⊢
  obtain ⟨C, hC⟩ := hR; refine ⟨|C|, ?_⟩
  filter_upwards [hC, mem_Icc_zero_one_nhdsWithin] with u hu hu01
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hu ⊢; rw [abs_mul, abs_of_nonneg hu01.1]
  exact (mul_le_mul hu01.2 hu (abs_nonneg _) zero_le_one).trans
    (by rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

private lemma isBigO_sq_of_isBigO_sq {R : ℝ → ℝ}
    (hR : R =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    (fun u : ℝ ↦ R u ^ 2) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rw [Asymptotics.isBigO_iff] at hR ⊢
  obtain ⟨C, hC⟩ := hR; refine ⟨C ^ 2, ?_⟩
  filter_upwards [hC, mem_Icc_zero_one_nhdsWithin] with u hu hu01
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)] at hu ⊢; rw [abs_pow]
  have hu2_le : u ^ 2 ≤ 1 := by nlinarith [hu01.1, hu01.2]
  exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans
    ((by ring : (C * u ^ 2) ^ 2 = C ^ 2 * (u ^ 2 * u ^ 2)).trans_le
      ((by gcongr : C ^ 2 * (u ^ 2 * u ^ 2) ≤ C ^ 2 * (1 * u ^ 2)).trans_eq (by ring)))

private lemma norm_toLp_const_eq {d : ℕ} (a : ℝ) :
    ‖WithLp.toLp 2 (fun _ : Fin d ↦ a)‖ = Real.sqrt d * |a| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; simp [Finset.sum_const]

/-- Centering forward error: mean reduction and subtraction rounding yield
`‖c_tilde u - (x - μ(x)1)‖₂ ≤ (c_m + 2 * c_sub) * u * ‖x‖₂ + O(u²)`. -/
theorem layernorm_stage2_centering {d : ℕ} (x : Fin d → ℝ)
    (m_tilde : ℝ → ℝ) (c_tilde : ℝ → Fin d → ℝ)
    {c_m c_sub : ℝ} (hcm : 0 ≤ c_m) (hcsub : 0 ≤ c_sub) {R_m R_sub : ℝ → ℝ}
    (hm : ∀ u : ℝ, 0 ≤ u → |m_tilde u - NeuralNetwork.coordMean x| ≤
      c_m * u * (‖WithLp.toLp 2 x‖ / Real.sqrt d) + |R_m u|)
    (hRm : R_m =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hsub : ∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (fun i ↦ c_tilde u i - (x i - m_tilde u))‖ ≤
      c_sub * u * (‖WithLp.toLp 2 x‖ + Real.sqrt d * |m_tilde u|) + |R_sub u|)
    (hRsub : R_sub =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ R_c : ℝ → ℝ, (∀ u : ℝ, 0 ≤ u →
      ‖WithLp.toLp 2 (fun i ↦ c_tilde u i - (x i - NeuralNetwork.coordMean x))‖ ≤
        (c_m + 2 * c_sub) * u * ‖WithLp.toLp 2 x‖ + |R_c u|) ∧
      R_c =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  let R_c : ℝ → ℝ := fun u ↦ Real.sqrt d * |R_m u| +
    (c_sub * c_m * ‖WithLp.toLp 2 x‖) * u ^ 2 + (c_sub * Real.sqrt d) * (u * |R_m u|) + |R_sub u|
  refine ⟨R_c, fun u hu ↦ ?_, ?_⟩
  · have hsqrt_dm : Real.sqrt d * |m_tilde u - NeuralNetwork.coordMean x| ≤
        c_m * u * ‖WithLp.toLp 2 x‖ + Real.sqrt d * |R_m u| := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, add_zero]; positivity
      · have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
        exact (mul_le_mul_of_nonneg_left (hm u hu) (Real.sqrt_nonneg _)).trans_eq
          (by field_simp [hsqrt_ne])
    have hsqrt_m_tilde : Real.sqrt d * |m_tilde u| ≤
        ‖WithLp.toLp 2 x‖ + c_m * u * ‖WithLp.toLp 2 x‖ + Real.sqrt d * |R_m u| := by
      have hm_abs : |m_tilde u| ≤
          |NeuralNetwork.coordMean x| + |m_tilde u - NeuralNetwork.coordMean x| := by
        have htri := abs_add_le (NeuralNetwork.coordMean x) (m_tilde u - NeuralNetwork.coordMean x)
        rwa [add_sub_cancel] at htri
      have hsqrt_m0 : Real.sqrt d * |NeuralNetwork.coordMean x| ≤ ‖WithLp.toLp 2 x‖ := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]; exact norm_nonneg _
        · exact (le_div_iff₀' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))).mp
            (abs_coordMean_le_norm_div_sqrt x)
      nlinarith [Real.sqrt_nonneg d]
    have hvec_eq : WithLp.toLp 2 (fun i ↦ c_tilde u i - (x i - NeuralNetwork.coordMean x)) =
        WithLp.toLp 2 (fun _ : Fin d ↦ -(m_tilde u - NeuralNetwork.coordMean x)) +
          WithLp.toLp 2 (fun i ↦ c_tilde u i - (x i - m_tilde u)) := by
      ext i; change c_tilde u i - (x i - NeuralNetwork.coordMean x) =
        -(m_tilde u - NeuralNetwork.coordMean x) + (c_tilde u i - (x i - m_tilde u)); ring
    have hRc_nn : 0 ≤ R_c u := by dsimp [R_c]; positivity
    rw [hvec_eq, abs_of_nonneg hRc_nn]
    have htri_vec := norm_add_le
      (WithLp.toLp 2 (fun _ : Fin d ↦ -(m_tilde u - NeuralNetwork.coordMean x)))
      (WithLp.toLp 2 (fun i ↦ c_tilde u i - (x i - m_tilde u)))
    rw [norm_toLp_const_eq, abs_neg] at htri_vec
    have hsub_bound : ‖WithLp.toLp 2 (fun i ↦ c_tilde u i - (x i - m_tilde u))‖ ≤
        c_sub * u * (‖WithLp.toLp 2 x‖ +
          (‖WithLp.toLp 2 x‖ + c_m * u * ‖WithLp.toLp 2 x‖ + Real.sqrt d * |R_m u|)) +
          |R_sub u| := (hsub u hu).trans (by gcongr)
    exact (htri_vec.trans (add_le_add hsqrt_dm hsub_bound)).trans_eq (by dsimp [R_c]; ring)
  · exact (((hRm.abs_left.const_mul_left (Real.sqrt d)).add
      (isBigO_const_mul_sq (c_sub * c_m * ‖WithLp.toLp 2 x‖))).add
      ((isBigO_mul_self_of_isBigO_sq hRm.abs_left).const_mul_left (c_sub * Real.sqrt d))).add
      hRsub.abs_left

/-- Variance forward error: centered-vector perturbation and squared-norm reduction rounding yield
`|v_tilde u - v| ≤ u * ((2 * c_c / √d) * √v * ‖x‖₂ + c_v * v) + O(u²)`. -/
theorem layernorm_stage3_variance {d : ℕ} (x : Fin d → ℝ)
    (c_tilde : ℝ → Fin d → ℝ) (v_tilde : ℝ → ℝ) {c_c c_v : ℝ} (hcc : 0 ≤ c_c) {R_c R_ev : ℝ → ℝ}
    (hc : ∀ u : ℝ, 0 ≤ u →
      ‖WithLp.toLp 2 (fun i ↦ c_tilde u i - (x i - NeuralNetwork.coordMean x))‖ ≤
        c_c * u * ‖WithLp.toLp 2 x‖ + |R_c u|)
    (hRc : R_c =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hev : ∀ u : ℝ, 0 ≤ u → |v_tilde u - (∑ i : Fin d, c_tilde u i ^ 2) / d| ≤
      c_v * u * NeuralNetwork.coordVar x + |R_ev u|)
    (hRev : R_ev =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ R_v : ℝ → ℝ, (∀ u : ℝ, 0 ≤ u → |v_tilde u - NeuralNetwork.coordVar x| ≤
      u * ((2 * c_c / Real.sqrt d) * Real.sqrt (NeuralNetwork.coordVar x) *
        ‖WithLp.toLp 2 x‖ + c_v * NeuralNetwork.coordVar x) + |R_v u|) ∧
      R_v =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  let c : Fin d → ℝ := fun i ↦ x i - NeuralNetwork.coordMean x
  let R_v : ℝ → ℝ := fun u ↦
    (2 * Real.sqrt (NeuralNetwork.coordVar x) / Real.sqrt d) * |R_c u| +
      ((c_c * ‖WithLp.toLp 2 x‖) ^ 2 / d) * u ^ 2 +
      (2 * c_c * ‖WithLp.toLp 2 x‖ / d) * (u * |R_c u|) + (1 / (d : ℝ)) * (R_c u ^ 2) + |R_ev u|
  refine ⟨R_v, fun u hu ↦ ?_, ?_⟩
  · have hnorm_c : ‖WithLp.toLp 2 c‖ = Real.sqrt d * Real.sqrt (NeuralNetwork.coordVar x) :=
      norm_toLp_sub_coordMean_eq x
    have hdiff_norm : |‖WithLp.toLp 2 (c_tilde u)‖ - ‖WithLp.toLp 2 c‖| ≤
        ‖WithLp.toLp 2 (fun i ↦ c_tilde u i - c i)‖ :=
      abs_norm_sub_norm_le (WithLp.toLp 2 (c_tilde u)) (WithLp.toLp 2 c)
    have hsum_norm : ‖WithLp.toLp 2 (c_tilde u)‖ + ‖WithLp.toLp 2 c‖ ≤
        2 * ‖WithLp.toLp 2 c‖ + ‖WithLp.toLp 2 (fun i ↦ c_tilde u i - c i)‖ := by
      have htri := norm_add_le (WithLp.toLp 2 c) (WithLp.toLp 2 (fun i ↦ c_tilde u i - c i))
      have hadd_eq : WithLp.toLp 2 c + WithLp.toLp 2 (fun i ↦ c_tilde u i - c i) =
          WithLp.toLp 2 (c_tilde u) := by ext i; change c i + (c_tilde u i - c i) = _; ring
      rw [hadd_eq] at htri; linarith
    have hsq_diff : |‖WithLp.toLp 2 (c_tilde u)‖ ^ 2 - ‖WithLp.toLp 2 c‖ ^ 2| ≤
        2 * ‖WithLp.toLp 2 c‖ * ‖WithLp.toLp 2 (fun i ↦ c_tilde u i - c i)‖ +
          ‖WithLp.toLp 2 (fun i ↦ c_tilde u i - c i)‖ ^ 2 := by
      have hsum_nn : 0 ≤ ‖WithLp.toLp 2 (c_tilde u)‖ + ‖WithLp.toLp 2 c‖ := by positivity
      rw [(by ring : ‖WithLp.toLp 2 (c_tilde u)‖ ^ 2 - ‖WithLp.toLp 2 c‖ ^ 2 =
        (‖WithLp.toLp 2 (c_tilde u)‖ - ‖WithLp.toLp 2 c‖) *
          (‖WithLp.toLp 2 (c_tilde u)‖ + ‖WithLp.toLp 2 c‖)), abs_mul, abs_of_nonneg hsum_nn]
      exact (mul_le_mul hdiff_norm hsum_norm hsum_nn (norm_nonneg _)).trans_eq (by ring)
    have hscale : 2 * ‖WithLp.toLp 2 c‖ / (d : ℝ) =
        2 * Real.sqrt (NeuralNetwork.coordVar x) / Real.sqrt d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        rw [hnorm_c, div_eq_div_iff hd_pos.ne' (Real.sqrt_pos.mpr hd_pos).ne']
        exact (by ring : 2 * (Real.sqrt d * Real.sqrt (NeuralNetwork.coordVar x)) * Real.sqrt d =
          2 * Real.sqrt (NeuralNetwork.coordVar x) * (Real.sqrt d * Real.sqrt d)).trans
          (by rw [Real.mul_self_sqrt hd_pos.le])
    have hdiv_sq : |(∑ i : Fin d, c_tilde u i ^ 2) / d - NeuralNetwork.coordVar x| ≤
        u * ((2 * c_c / Real.sqrt d) * Real.sqrt (NeuralNetwork.coordVar x) * ‖WithLp.toLp 2 x‖) +
          ((2 * Real.sqrt (NeuralNetwork.coordVar x) / Real.sqrt d) * |R_c u| +
            ((c_c * ‖WithLp.toLp 2 x‖) ^ 2 / d) * u ^ 2 +
            (2 * c_c * ‖WithLp.toLp 2 x‖ / d) * (u * |R_c u|) + (1 / (d : ℝ)) * (R_c u ^ 2)) := by
      have hlhs : (∑ i : Fin d, c_tilde u i ^ 2) / d - NeuralNetwork.coordVar x =
          (‖WithLp.toLp 2 (c_tilde u)‖ ^ 2 - ‖WithLp.toLp 2 c‖ ^ 2) / (d : ℝ) := by
        rw [NeuralNetwork.coordVar_def, ← sub_div]; simp [EuclideanSpace.norm_sq_eq, sq_abs, c]
      rw [hlhs, abs_div, Nat.abs_cast]
      have hcu := hc u hu
      have hnum_bound := hsq_diff.trans (add_le_add (mul_le_mul_of_nonneg_left hcu (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) hcu 2))
      exact (div_le_div_of_nonneg_right hnum_bound (Nat.cast_nonneg d)).trans_eq
        ((by ring : (2 * ‖WithLp.toLp 2 c‖ * (c_c * u * ‖WithLp.toLp 2 x‖ + |R_c u|) +
          (c_c * u * ‖WithLp.toLp 2 x‖ + |R_c u|) ^ 2) / (d : ℝ) =
            (2 * ‖WithLp.toLp 2 c‖ / (d : ℝ)) * (c_c * u * ‖WithLp.toLp 2 x‖ + |R_c u|) +
              ((c_c * u * ‖WithLp.toLp 2 x‖) ^ 2 +
                2 * (c_c * u * ‖WithLp.toLp 2 x‖) * |R_c u| + |R_c u| ^ 2) / (d : ℝ)).trans
          (by rw [hscale, sq_abs]; ring))
    have htri := abs_add_le (v_tilde u - (∑ i : Fin d, c_tilde u i ^ 2) / d)
      ((∑ i : Fin d, c_tilde u i ^ 2) / d - NeuralNetwork.coordVar x)
    rw [sub_add_sub_cancel] at htri
    have hRv_nn : 0 ≤ R_v u := by dsimp [R_v]; positivity
    rw [abs_of_nonneg hRv_nn]
    exact (htri.trans (add_le_add (hev u hu) hdiv_sq)).trans_eq (by dsimp [R_v]; ring)
  · exact ((((hRc.abs_left.const_mul_left
      (2 * Real.sqrt (NeuralNetwork.coordVar x) / Real.sqrt d)).add
      (isBigO_const_mul_sq ((c_c * ‖WithLp.toLp 2 x‖) ^ 2 / d))).add
      ((isBigO_mul_self_of_isBigO_sq hRc.abs_left).const_mul_left
        (2 * c_c * ‖WithLp.toLp 2 x‖ / d))).add
      ((isBigO_sq_of_isBigO_sq hRc).const_mul_left (1 / (d : ℝ)))).add hRev.abs_left

/-- Reciprocal square-root forward error bound from variance perturbation and inverse-square-root
rounding. -/
theorem layernorm_stage3_rsqrt {d : ℕ} (x : Fin d → ℝ) {eps : ℝ} (heps : 0 < eps)
    (v_tilde α_tilde : ℝ → ℝ) {a_v b_v c_rsqrt : ℝ} {R_v R_α : ℝ → ℝ}
    (hv : ∀ u : ℝ, 0 ≤ u → |v_tilde u - NeuralNetwork.coordVar x| ≤
      u * (a_v * Real.sqrt (NeuralNetwork.coordVar x) * ‖WithLp.toLp 2 x‖ +
        b_v * NeuralNetwork.coordVar x) + |R_v u|)
    (hRv : R_v =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hα : ∀ u : ℝ, 0 ≤ u → |α_tilde u - (NeuralNetwork.coordVar x + eps) ^ (-(1 : ℝ) / 2)| ≤
      |v_tilde u - NeuralNetwork.coordVar x| /
        (2 * (NeuralNetwork.coordVar x + eps) ^ ((3 : ℝ) / 2)) +
        c_rsqrt * u / Real.sqrt (NeuralNetwork.coordVar x + eps) + |R_α u|)
    (hRα : R_α =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ R_α' : ℝ → ℝ, (∀ u : ℝ, 0 ≤ u →
      |α_tilde u - (NeuralNetwork.coordVar x + eps) ^ (-(1 : ℝ) / 2)| ≤
        u * ((a_v * Real.sqrt (NeuralNetwork.coordVar x) * ‖WithLp.toLp 2 x‖ +
          b_v * NeuralNetwork.coordVar x) /
          (2 * (NeuralNetwork.coordVar x + eps) ^ ((3 : ℝ) / 2)) +
          c_rsqrt / Real.sqrt (NeuralNetwork.coordVar x + eps)) + |R_α' u|) ∧
      R_α' =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  have hden_pos : 0 < 2 * (NeuralNetwork.coordVar x + eps) ^ ((3 : ℝ) / 2) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (NeuralNetwork.coordVar_add_pos x heps) _)
  let R_α' : ℝ → ℝ := fun u ↦
    |R_v u| / (2 * (NeuralNetwork.coordVar x + eps) ^ ((3 : ℝ) / 2)) + |R_α u|
  refine ⟨R_α', fun u hu ↦ ?_, ?_⟩
  · have hRα'_nn : 0 ≤ R_α' u := by dsimp [R_α']; positivity
    rw [abs_of_nonneg hRα'_nn]
    exact ((hα u hu).trans (add_le_add_left (add_le_add_left
      (div_le_div_of_nonneg_right (hv u hu) hden_pos.le) _) _)).trans_eq (by dsimp [R_α']; ring)
  · have hRv_div : (fun u : ℝ ↦ |R_v u| /
        (2 * (NeuralNetwork.coordVar x + eps) ^ ((3 : ℝ) / 2))) =O[𝓝[≥] (0 : ℝ)]
        fun u : ℝ ↦ u ^ 2 := by
      simpa [div_eq_mul_inv, mul_comm] using hRv.abs_left.const_mul_left
        (1 / (2 * (NeuralNetwork.coordVar x + eps) ^ ((3 : ℝ) / 2)))
    exact hRv_div.add hRα.abs_left

/-- Normalization-core forward error: combining centering error, reciprocal square-root error, and
entrywise multiplication error against `lnFactor` yields
`‖g_tilde u - g‖₂ ≤ u * a_bar_ln * lnFactor v eps * ‖x‖₂ + O(u²)`. -/
theorem layernorm_stage4_core {d : ℕ} (x : Fin d → ℝ) {eps : ℝ} (heps : 0 < eps)
    (c_tilde g_tilde : ℝ → Fin d → ℝ) (α_tilde : ℝ → ℝ)
    {c_c a_v b_v c_rsqrt c_mul : ℝ}
    (hcc : 0 ≤ c_c) (hav : 0 ≤ a_v) (hbv : 0 ≤ b_v) (hcrsqrt : 0 ≤ c_rsqrt) (hcmul : 0 ≤ c_mul)
    {R_c R_α R_mul : ℝ → ℝ}
    (hc : ∀ u : ℝ, 0 ≤ u →
      ‖WithLp.toLp 2 (fun i ↦ c_tilde u i - (x i - NeuralNetwork.coordMean x))‖ ≤
        c_c * u * ‖WithLp.toLp 2 x‖ + |R_c u|)
    (hRc : R_c =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hα : ∀ u : ℝ, 0 ≤ u → |α_tilde u - (NeuralNetwork.coordVar x + eps) ^ (-(1 : ℝ) / 2)| ≤
      u * ((a_v * Real.sqrt (NeuralNetwork.coordVar x) * ‖WithLp.toLp 2 x‖ +
        b_v * NeuralNetwork.coordVar x) /
        (2 * (NeuralNetwork.coordVar x + eps) ^ ((3 : ℝ) / 2)) +
        c_rsqrt / Real.sqrt (NeuralNetwork.coordVar x + eps)) + |R_α u|)
    (hRα : R_α =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hmul : ∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (fun i ↦ g_tilde u i - α_tilde u * c_tilde u i)‖ ≤
      c_mul * u * (‖WithLp.toLp 2 x‖ / Real.sqrt (NeuralNetwork.coordVar x + eps)) + |R_mul u|)
    (hRmul : R_mul =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ R_g : ℝ → ℝ, (∀ u : ℝ, 0 ≤ u →
      ‖WithLp.toLp 2 (fun i ↦ g_tilde u i -
        (x i - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x + eps))‖ ≤
        u * (c_c + c_rsqrt + c_mul + (a_v * Real.sqrt d + b_v) / 2) *
          lnFactor (NeuralNetwork.coordVar x) eps * ‖WithLp.toLp 2 x‖ + |R_g u|) ∧
      R_g =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  let v : ℝ := NeuralNetwork.coordVar x
  let α : ℝ := (v + eps) ^ (-(1 : ℝ) / 2)
  let c : Fin d → ℝ := fun i ↦ x i - NeuralNetwork.coordMean x
  let A_α : ℝ := (a_v * Real.sqrt v * ‖WithLp.toLp 2 x‖ + b_v * v) /
    (2 * (v + eps) ^ ((3 : ℝ) / 2)) + c_rsqrt / Real.sqrt (v + eps)
  let B_c : ℝ := c_c * ‖WithLp.toLp 2 x‖
  have hv : 0 ≤ v := NeuralNetwork.coordVar_nonneg x
  have hve : 0 < v + eps := NeuralNetwork.coordVar_add_pos x heps
  have hln_pos : 0 < lnFactor v eps := lnFactor_pos hv heps
  have hα_nonneg : 0 ≤ α := Real.rpow_nonneg hve.le _
  have hα_eq_inv : α = (Real.sqrt (v + eps))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hve.le]; norm_num [α]
  have hAα_nonneg : 0 ≤ A_α := by dsimp [A_α]; positivity
  let R_g : ℝ → ℝ := fun u ↦ (1 / Real.sqrt (v + eps)) * |R_c u| + ‖WithLp.toLp 2 c‖ * |R_α u| +
    (A_α * B_c) * u ^ 2 + A_α * (u * |R_c u|) + B_c * (u * |R_α u|) + |R_α u| * |R_c u| + |R_mul u|
  refine ⟨R_g, fun u hu ↦ ?_, ?_⟩
  · have hnorm_c_le : ‖WithLp.toLp 2 c‖ ≤ ‖WithLp.toLp 2 x‖ := norm_toLp_sub_coordMean_le x
    have h1_le : 1 / Real.sqrt (v + eps) ≤ lnFactor v eps := one_div_sqrt_le_lnFactor hv heps
    have hv_le : v / (v + eps) ^ ((3 : ℝ) / 2) ≤ lnFactor v eps :=
      div_rpow_three_halves_le_lnFactor hv heps
    have hterm1 : α * (c_c * u * ‖WithLp.toLp 2 x‖ + |R_c u|) ≤
        u * c_c * lnFactor v eps * ‖WithLp.toLp 2 x‖ + (1 / Real.sqrt (v + eps)) * |R_c u| := by
      rw [hα_eq_inv, ← one_div]
      exact (by ring : (1 / Real.sqrt (v + eps)) * (c_c * u * ‖WithLp.toLp 2 x‖ + |R_c u|) =
        u * c_c * (1 / Real.sqrt (v + eps)) * ‖WithLp.toLp 2 x‖ +
          (1 / Real.sqrt (v + eps)) * |R_c u|).trans_le (by gcongr)
    have hterm2 : ‖WithLp.toLp 2 c‖ * (u * A_α + |R_α u|) ≤
        u * (c_rsqrt + (a_v * Real.sqrt d + b_v) / 2) * lnFactor v eps * ‖WithLp.toLp 2 x‖ +
          ‖WithLp.toLp 2 c‖ * |R_α u| := by
      have hcv_id : ‖WithLp.toLp 2 c‖ * Real.sqrt v = Real.sqrt d * v := by
        rw [norm_toLp_sub_coordMean_eq x, mul_assoc, Real.mul_self_sqrt hv]
      have hpartA : ‖WithLp.toLp 2 c‖ * ((a_v * Real.sqrt v * ‖WithLp.toLp 2 x‖ + b_v * v) /
          (2 * (v + eps) ^ ((3 : ℝ) / 2))) ≤
          ((a_v * Real.sqrt d + b_v) / 2) * lnFactor v eps * ‖WithLp.toLp 2 x‖ := by
        calc
          ‖WithLp.toLp 2 c‖ * ((a_v * Real.sqrt v * ‖WithLp.toLp 2 x‖ + b_v * v) /
              (2 * (v + eps) ^ ((3 : ℝ) / 2)))
              = (a_v * (‖WithLp.toLp 2 c‖ * Real.sqrt v) * ‖WithLp.toLp 2 x‖ +
                  b_v * v * ‖WithLp.toLp 2 c‖) / (2 * (v + eps) ^ ((3 : ℝ) / 2)) := by ring
          _ ≤ (a_v * (Real.sqrt d * v) * ‖WithLp.toLp 2 x‖ +
                b_v * v * ‖WithLp.toLp 2 x‖) / (2 * (v + eps) ^ ((3 : ℝ) / 2)) := by
              rw [hcv_id]; gcongr
          _ = ((a_v * Real.sqrt d + b_v) / 2) * (v / (v + eps) ^ ((3 : ℝ) / 2)) *
                ‖WithLp.toLp 2 x‖ := by ring
          _ ≤ ((a_v * Real.sqrt d + b_v) / 2) * lnFactor v eps * ‖WithLp.toLp 2 x‖ := by gcongr
      have hpartB : ‖WithLp.toLp 2 c‖ * (c_rsqrt / Real.sqrt (v + eps)) ≤
          c_rsqrt * lnFactor v eps * ‖WithLp.toLp 2 x‖ :=
        (by ring : ‖WithLp.toLp 2 c‖ * (c_rsqrt / Real.sqrt (v + eps)) =
          c_rsqrt * ((1 / Real.sqrt (v + eps)) * ‖WithLp.toLp 2 c‖)).trans_le
          ((mul_le_mul_of_nonneg_left
            (mul_le_mul h1_le hnorm_c_le (norm_nonneg _) hln_pos.le) hcrsqrt).trans_eq (by ring))
      exact (by dsimp [A_α]; ring : ‖WithLp.toLp 2 c‖ * (u * A_α + |R_α u|) =
        u * (‖WithLp.toLp 2 c‖ * ((a_v * Real.sqrt v * ‖WithLp.toLp 2 x‖ + b_v * v) /
          (2 * (v + eps) ^ ((3 : ℝ) / 2))) + ‖WithLp.toLp 2 c‖ * (c_rsqrt / Real.sqrt (v + eps))) +
          ‖WithLp.toLp 2 c‖ * |R_α u|).trans_le
        ((add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hpartA hpartB) hu) _).trans_eq
          (by ring))
    have hterm4 : c_mul * u * (‖WithLp.toLp 2 x‖ / Real.sqrt (v + eps)) ≤
        u * c_mul * lnFactor v eps * ‖WithLp.toLp 2 x‖ :=
      (by ring : c_mul * u * (‖WithLp.toLp 2 x‖ / Real.sqrt (v + eps)) =
        u * c_mul * (1 / Real.sqrt (v + eps)) * ‖WithLp.toLp 2 x‖).trans_le (by gcongr)
    have hdecomp : WithLp.toLp 2 (fun i ↦ g_tilde u i - c i / Real.sqrt (v + eps)) =
        WithLp.toLp 2 (fun i ↦ g_tilde u i - α_tilde u * c_tilde u i) +
          (α • WithLp.toLp 2 (fun i ↦ c_tilde u i - c i) +
            ((α_tilde u - α) • WithLp.toLp 2 c +
              (α_tilde u - α) • WithLp.toLp 2 (fun i ↦ c_tilde u i - c i))) := by
      ext i
      have hci : c i / Real.sqrt (v + eps) = α * c i := by
        rw [hα_eq_inv, div_eq_mul_inv, mul_comm]
      change g_tilde u i - c i / Real.sqrt (v + eps) =
        (g_tilde u i - α_tilde u * c_tilde u i) + (α * (c_tilde u i - c i) +
          ((α_tilde u - α) * c i + (α_tilde u - α) * (c_tilde u i - c i)))
      rw [hci]; ring
    have hRg_nn : 0 ≤ R_g u := by dsimp [R_g]; positivity
    rw [hdecomp, abs_of_nonneg hRg_nn]
    have hsub1 := norm_add_le
      (WithLp.toLp 2 (fun i ↦ g_tilde u i - α_tilde u * c_tilde u i))
      (α • WithLp.toLp 2 (fun i ↦ c_tilde u i - c i) +
        ((α_tilde u - α) • WithLp.toLp 2 c +
          (α_tilde u - α) • WithLp.toLp 2 (fun i ↦ c_tilde u i - c i)))
    have hsub2 := norm_add_le (α • WithLp.toLp 2 (fun i ↦ c_tilde u i - c i))
      ((α_tilde u - α) • WithLp.toLp 2 c +
        (α_tilde u - α) • WithLp.toLp 2 (fun i ↦ c_tilde u i - c i))
    have hsub3 := norm_add_le ((α_tilde u - α) • WithLp.toLp 2 c)
      ((α_tilde u - α) • WithLp.toLp 2 (fun i ↦ c_tilde u i - c i))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_nonneg] at hsub2
    rw [norm_smul, norm_smul, Real.norm_eq_abs] at hsub3
    have hα_u : |α_tilde u - α| ≤ u * A_α + |R_α u| := hα u hu
    have hc_u := hc u hu
    have hc_Bc : ‖WithLp.toLp 2 (fun i ↦ c_tilde u i - c i)‖ ≤ B_c * u + |R_c u| := by
      simpa [B_c, mul_assoc, mul_comm, mul_left_comm] using hc_u
    have hm1 := (hmul u hu).trans (add_le_add_left hterm4 _)
    have hm2 := (mul_le_mul_of_nonneg_left hc_u hα_nonneg).trans hterm1
    have hm3 : |α_tilde u - α| * ‖WithLp.toLp 2 c‖ ≤
        u * (c_rsqrt + (a_v * Real.sqrt d + b_v) / 2) * lnFactor v eps * ‖WithLp.toLp 2 x‖ +
          ‖WithLp.toLp 2 c‖ * |R_α u| := by
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hα_u (norm_nonneg _)).trans hterm2
    have hm4 := mul_le_mul hα_u hc_Bc (norm_nonneg _) (by positivity)
    have hlin : (u * c_mul * lnFactor v eps * ‖WithLp.toLp 2 x‖ + |R_mul u|) +
        ((u * c_c * lnFactor v eps * ‖WithLp.toLp 2 x‖ + (1 / Real.sqrt (v + eps)) * |R_c u|) +
          ((u * (c_rsqrt + (a_v * Real.sqrt d + b_v) / 2) * lnFactor v eps * ‖WithLp.toLp 2 x‖ +
            ‖WithLp.toLp 2 c‖ * |R_α u|) + (u * A_α + |R_α u|) * (B_c * u + |R_c u|))) =
        u * (c_c + c_rsqrt + c_mul + (a_v * Real.sqrt d + b_v) / 2) *
          lnFactor v eps * ‖WithLp.toLp 2 x‖ + R_g u := by dsimp [R_g]; ring
    linarith
  · have hprod_R : (fun u : ℝ ↦ |R_α u| * |R_c u|) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
      have h42 : (fun u : ℝ ↦ u ^ 2 * u ^ 2) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
        simpa [sq] using isBigO_sq_of_isBigO_sq
          (Asymptotics.isBigO_refl (fun u : ℝ ↦ u ^ 2) (𝓝[≥] (0 : ℝ)))
      exact (hRα.abs_left.mul hRc.abs_left).trans h42
    exact ((((((hRc.abs_left.const_mul_left (1 / Real.sqrt (v + eps))).add
      (hRα.abs_left.const_mul_left ‖WithLp.toLp 2 c‖)).add
      (isBigO_const_mul_sq (A_α * B_c))).add
      ((isBigO_mul_self_of_isBigO_sq hRc.abs_left).const_mul_left A_α)).add
      ((isBigO_mul_self_of_isBigO_sq hRα.abs_left).const_mul_left B_c)).add
      hprod_R).add hRmul.abs_left

/-- Absolute LayerNorm normalization-path forward error: propagating `‖g_tilde u - g‖₂` through
finite-precision scaling by `γ` gives `‖Z_tilde u - Z^{LN}_ε(x)‖₂ ≤ u * M_{LN}(x, ε) + O(u²)`. -/
theorem layernorm_forward_error_abs {d : ℕ} (γ x : Fin d → ℝ) {eps : ℝ} (heps : 0 < eps)
    (g_tilde Z_tilde : ℝ → Fin d → ℝ) {a_bar_ln c_γ : ℝ} (hcγ : 0 ≤ c_γ) {R_g R_γ : ℝ → ℝ}
    (hg : ∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (fun i ↦ g_tilde u i -
      (x i - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x + eps))‖ ≤
      u * a_bar_ln * lnFactor (NeuralNetwork.coordVar x) eps * ‖WithLp.toLp 2 x‖ + |R_g u|)
    (hRg : R_g =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hγ : ∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (fun i ↦ Z_tilde u i - γ i * g_tilde u i)‖ ≤
      c_γ * u * diagL2Norm γ * ‖WithLp.toLp 2 (fun i ↦
        (x i - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x + eps))‖ + |R_γ u|)
    (hRγ : R_γ =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ R : ℝ → ℝ, (∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (Z_tilde u - layerNormPath eps γ x)‖ ≤
      u * lnAbsMag d γ x eps (a_bar_ln + c_γ) + |R u|) ∧
      R =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  let g : Fin d → ℝ :=
    fun i ↦ (x i - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x + eps)
  let R : ℝ → ℝ := fun u ↦ diagL2Norm γ * |R_g u| + |R_γ u|
  refine ⟨R, fun u hu ↦ ?_, ?_⟩
  · have hg_norm : ‖WithLp.toLp 2 g‖ ≤
        lnFactor (NeuralNetwork.coordVar x) eps * ‖WithLp.toLp 2 x‖ := by
      rw [norm_toLp_normCore_eq heps]
      exact (by ring : ‖WithLp.toLp 2 (fun i ↦ x i - NeuralNetwork.coordMean x)‖ /
        Real.sqrt (NeuralNetwork.coordVar x + eps) =
          (1 / Real.sqrt (NeuralNetwork.coordVar x + eps)) *
            ‖WithLp.toLp 2 (fun i ↦ x i - NeuralNetwork.coordMean x)‖).trans_le
        (mul_le_mul (one_div_sqrt_le_lnFactor (NeuralNetwork.coordVar_nonneg x) heps)
          (norm_toLp_sub_coordMean_le x) (norm_nonneg _)
          (lnFactor_pos (NeuralNetwork.coordVar_nonneg x) heps).le)
    have hdecomp : WithLp.toLp 2 (Z_tilde u - layerNormPath eps γ x) =
        WithLp.toLp 2 (fun i ↦ γ i * (g_tilde u i - g i)) +
          WithLp.toLp 2 (fun i ↦ Z_tilde u i - γ i * g_tilde u i) := by
      ext i; change Z_tilde u i - layerNormPath eps γ x i =
        γ i * (g_tilde u i - g i) + (Z_tilde u i - γ i * g_tilde u i)
      rw [layerNormPath_apply]; dsimp [g]; ring
    have hdiag_nn : 0 ≤ diagL2Norm γ := diagL2Norm_nonneg γ
    have hR_nn : 0 ≤ R u := by dsimp [R]; positivity
    rw [hdecomp, abs_of_nonneg hR_nn]
    exact (((norm_add_le _ _).trans (add_le_add (norm_toLp_mul_le_diagL2Norm γ _) (hγ u hu))).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hg u hu) hdiag_nn)
        (add_le_add_left (mul_le_mul_of_nonneg_left hg_norm (by positivity)) _))).trans_eq
      (by rw [lnAbsMag_def]; dsimp [R]; ring)
  · exact (hRg.abs_left.const_mul_left (diagL2Norm γ)).add hRγ.abs_left

/-- Relative LayerNorm normalization-path forward error: when `0 < ‖Z^{LN}_ε(x)‖₂`, dividing the
absolute error bound by `‖Z^{LN}_ε(x)‖₂` gives `u * C_{LN}(x, ε) + O(u²)`. -/
theorem layernorm_forward_error_rel {d : ℕ} (γ x : Fin d → ℝ) {eps : ℝ} (heps : 0 < eps)
    (hZ : 0 < ‖WithLp.toLp 2 (layerNormPath eps γ x)‖)
    (g_tilde Z_tilde : ℝ → Fin d → ℝ) {a_bar_ln c_γ : ℝ} (hcγ : 0 ≤ c_γ) {R_g R_γ : ℝ → ℝ}
    (hg : ∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (fun i ↦ g_tilde u i -
      (x i - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x + eps))‖ ≤
      u * a_bar_ln * lnFactor (NeuralNetwork.coordVar x) eps * ‖WithLp.toLp 2 x‖ + |R_g u|)
    (hRg : R_g =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hγ : ∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (fun i ↦ Z_tilde u i - γ i * g_tilde u i)‖ ≤
      c_γ * u * diagL2Norm γ * ‖WithLp.toLp 2 (fun i ↦
        (x i - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x + eps))‖ + |R_γ u|)
    (hRγ : R_γ =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ R : ℝ → ℝ, (∀ u : ℝ, 0 ≤ u →
      ‖WithLp.toLp 2 (Z_tilde u - layerNormPath eps γ x)‖ /
        ‖WithLp.toLp 2 (layerNormPath eps γ x)‖ ≤
        u * lnRelCoeff d γ x eps (a_bar_ln + c_γ) + |R u|) ∧
      R =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  obtain ⟨R_abs, hR_abs_bound, hR_abs_bigO⟩ :=
    layernorm_forward_error_abs γ x heps g_tilde Z_tilde hcγ hg hRg hγ hRγ
  refine ⟨fun u ↦ R_abs u / ‖WithLp.toLp 2 (layerNormPath eps γ x)‖, fun u hu ↦ ?_, ?_⟩
  · rw [abs_div, abs_of_pos hZ, lnRelCoeff_def, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (hR_abs_bound u hu) hZ.le
  · simpa [div_eq_mul_inv, mul_comm] using
      hR_abs_bigO.const_mul_left (1 / ‖WithLp.toLp 2 (layerNormPath eps γ x)‖)

/-- End-to-end five-stage floating-point LayerNorm forward error: assembling centering, variance,
reciprocal square-root, normalization-core, and gain-scaling error bounds produces an explicit
`a_ln > 0` satisfying both absolute and relative `O(u²)` forward error bounds. -/
theorem layernorm_forward_error_of_stages {d : ℕ} (γ x : Fin d → ℝ) {eps : ℝ} (heps : 0 < eps)
    (m_tilde : ℝ → ℝ) (c_tilde : ℝ → Fin d → ℝ) (v_tilde α_tilde : ℝ → ℝ)
    (g_tilde Z_tilde : ℝ → Fin d → ℝ) {c_m c_sub c_v c_rsqrt c_mul c_γ : ℝ}
    (hcm : 0 < c_m) (hcsub : 0 ≤ c_sub) (hcv : 0 ≤ c_v)
    (hcrsqrt : 0 ≤ c_rsqrt) (hcmul : 0 ≤ c_mul) (hcγ : 0 ≤ c_γ)
    {R_m R_sub R_ev R_α R_mul R_γ : ℝ → ℝ}
    (hm : ∀ u : ℝ, 0 ≤ u → |m_tilde u - NeuralNetwork.coordMean x| ≤
      c_m * u * (‖WithLp.toLp 2 x‖ / Real.sqrt d) + |R_m u|)
    (hRm : R_m =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hsub : ∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (fun i ↦ c_tilde u i - (x i - m_tilde u))‖ ≤
      c_sub * u * (‖WithLp.toLp 2 x‖ + Real.sqrt d * |m_tilde u|) + |R_sub u|)
    (hRsub : R_sub =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hev : ∀ u : ℝ, 0 ≤ u → |v_tilde u - (∑ i : Fin d, c_tilde u i ^ 2) / d| ≤
      c_v * u * NeuralNetwork.coordVar x + |R_ev u|)
    (hRev : R_ev =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hα : ∀ u : ℝ, 0 ≤ u → |α_tilde u - (NeuralNetwork.coordVar x + eps) ^ (-(1 : ℝ) / 2)| ≤
      |v_tilde u - NeuralNetwork.coordVar x| /
        (2 * (NeuralNetwork.coordVar x + eps) ^ ((3 : ℝ) / 2)) +
        c_rsqrt * u / Real.sqrt (NeuralNetwork.coordVar x + eps) + |R_α u|)
    (hRα : R_α =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hmul : ∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (fun i ↦ g_tilde u i - α_tilde u * c_tilde u i)‖ ≤
      c_mul * u * (‖WithLp.toLp 2 x‖ / Real.sqrt (NeuralNetwork.coordVar x + eps)) + |R_mul u|)
    (hRmul : R_mul =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2)
    (hγ : ∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (fun i ↦ Z_tilde u i - γ i * g_tilde u i)‖ ≤
      c_γ * u * diagL2Norm γ * ‖WithLp.toLp 2 (fun i ↦
        (x i - NeuralNetwork.coordMean x) / Real.sqrt (NeuralNetwork.coordVar x + eps))‖ + |R_γ u|)
    (hRγ : R_γ =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) :
    ∃ a_ln : ℝ, 0 < a_ln ∧
      (∃ R : ℝ → ℝ, (∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (Z_tilde u - layerNormPath eps γ x)‖ ≤
        u * lnAbsMag d γ x eps a_ln + |R u|) ∧ R =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) ∧
      (0 < ‖WithLp.toLp 2 (layerNormPath eps γ x)‖ →
        ∃ R_rel : ℝ → ℝ, (∀ u : ℝ, 0 ≤ u →
          ‖WithLp.toLp 2 (Z_tilde u - layerNormPath eps γ x)‖ /
            ‖WithLp.toLp 2 (layerNormPath eps γ x)‖ ≤
            u * lnRelCoeff d γ x eps a_ln + |R_rel u|) ∧
          R_rel =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) := by
  have hcc : 0 ≤ c_m + 2 * c_sub := by linarith
  obtain ⟨R_c, hRc_bound, hRc_bigO⟩ :=
    layernorm_stage2_centering x m_tilde c_tilde hcm.le hcsub hm hRm hsub hRsub
  have hav : 0 ≤ 2 * (c_m + 2 * c_sub) / Real.sqrt d := by positivity
  obtain ⟨R_v, hRv_bound, hRv_bigO⟩ :=
    layernorm_stage3_variance x c_tilde v_tilde hcc hRc_bound hRc_bigO hev hRev
  obtain ⟨R_α', hRα'_bound, hRα'_bigO⟩ :=
    layernorm_stage3_rsqrt x heps v_tilde α_tilde hRv_bound hRv_bigO hα hRα
  obtain ⟨R_g, hRg_bound, hRg_bigO⟩ :=
    layernorm_stage4_core x heps c_tilde g_tilde α_tilde hcc hav hcv hcrsqrt hcmul
      hRc_bound hRc_bigO hRα'_bound hRα'_bigO hmul hRmul
  let a_bar_ln : ℝ := (c_m + 2 * c_sub) + c_rsqrt + c_mul +
    (2 * (c_m + 2 * c_sub) / Real.sqrt d * Real.sqrt d + c_v) / 2
  refine ⟨a_bar_ln + c_γ, by dsimp [a_bar_ln]; positivity,
    layernorm_forward_error_abs γ x heps g_tilde Z_tilde hcγ hRg_bound hRg_bigO hγ hRγ,
    fun hZ ↦ layernorm_forward_error_rel γ x heps hZ g_tilde Z_tilde hcγ
      hRg_bound hRg_bigO hγ hRγ⟩

/-- Concrete non-vacuity witness on `Fin 2 → ℝ` (`x = ![1, -1]`, `γ = ![1, 1]`, `eps = 1`). -/
theorem exists_nontrivial_layernorm_error :
    let x : Fin 2 → ℝ := ![1, -1]; let γ : Fin 2 → ℝ := ![1, 1]
    let eps : ℝ := 1; let a_ln : ℝ := 1
    ∃ Z_tilde : ℝ → Fin 2 → ℝ,
      0 < ‖WithLp.toLp 2 (layerNormPath eps γ x)‖ ∧
      0 < lnAbsMag 2 γ x eps a_ln ∧ 0 < lnRelCoeff 2 γ x eps a_ln ∧
      (∀ u : ℝ, 0 < u → Z_tilde u ≠ layerNormPath eps γ x) ∧
      (∃ R : ℝ → ℝ, (∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (Z_tilde u - layerNormPath eps γ x)‖ ≤
        u * lnAbsMag 2 γ x eps a_ln + |R u|) ∧ R =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) ∧
      (∃ R_rel : ℝ → ℝ, (∀ u : ℝ, 0 ≤ u →
        ‖WithLp.toLp 2 (Z_tilde u - layerNormPath eps γ x)‖ /
          ‖WithLp.toLp 2 (layerNormPath eps γ x)‖ ≤
          u * lnRelCoeff 2 γ x eps a_ln + |R_rel u|) ∧
        R_rel =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2) := by
  dsimp only
  let x : Fin 2 → ℝ := ![1, -1]; let γ : Fin 2 → ℝ := ![1, 1]
  let eps : ℝ := 1; let a_ln : ℝ := 1
  let Z_tilde : ℝ → Fin 2 → ℝ := fun u i ↦ (1 + u) * layerNormPath eps γ x i
  have hmean : NeuralNetwork.coordMean x = 0 := by
    simp [x, NeuralNetwork.coordMean_def, Fin.sum_univ_two]
  have hvar : NeuralNetwork.coordVar x = 1 := by
    simp [x, hmean, NeuralNetwork.coordVar_def, Fin.sum_univ_two]
  have hdiag : diagL2Norm γ = 1 := by
    have hmat : Matrix.diagonal γ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [γ, Matrix.diagonal]
    rw [diagL2Norm_def, hmat, Matrix.l2OpNorm_one]
  have hnorm_x : ‖WithLp.toLp 2 x‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_two]; norm_num
  have hnorm_Z : ‖WithLp.toLp 2 (layerNormPath eps γ x)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, layerNormPath_apply, hmean, hvar, eps, γ, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_zero, one_mul, Real.norm_eq_abs, sq_abs, div_pow]
    norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hmag_gt_one : 1 < lnAbsMag 2 γ x eps a_ln := by
    rw [lnAbsMag_def, hdiag, hvar, hnorm_x, lnFactor_def]; dsimp [eps, a_ln]
    have h12 : (1 + 1 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
      rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.sqrt_eq_rpow,
        ← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
      norm_num
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [h12, show 1 * ((1 + 2 * 1) / (2 * Real.sqrt 2)) * (1 * Real.sqrt 2) = 3 / 2 by
      field_simp [hsqrt2]; norm_num]; norm_num
  have hdiff_norm : ∀ u : ℝ, 0 ≤ u → ‖WithLp.toLp 2 (Z_tilde u - layerNormPath eps γ x)‖ = u := by
    intro u hu
    have heq : WithLp.toLp 2 (Z_tilde u - layerNormPath eps γ x) =
        u • WithLp.toLp 2 (layerNormPath eps γ x) := by
      ext i; change Z_tilde u i - layerNormPath eps γ x i = u * layerNormPath eps γ x i
      dsimp [Z_tilde]; ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, hnorm_Z, mul_one]
  refine ⟨Z_tilde, by rw [hnorm_Z]; exact zero_lt_one, zero_lt_one.trans hmag_gt_one,
    by rw [lnRelCoeff_def, hnorm_Z, div_one]; exact zero_lt_one.trans hmag_gt_one, ?_, ?_, ?_⟩
  · intro u hu h0
    have hnorm0 : ‖WithLp.toLp 2 (Z_tilde u - layerNormPath eps γ x)‖ = 0 := by
      rw [h0, sub_self]; simp
    rw [hdiff_norm u hu.le] at hnorm0; linarith
  · refine ⟨fun _ ↦ 0, fun u hu ↦ ?_, Asymptotics.isBigO_zero _ _⟩
    rw [hdiff_norm u hu, abs_zero, add_zero]; nlinarith [hmag_gt_one]
  · refine ⟨fun _ ↦ 0, fun u hu ↦ ?_, Asymptotics.isBigO_zero _ _⟩
    rw [hdiff_norm u hu, hnorm_Z, div_one, lnRelCoeff_def, hnorm_Z, div_one, abs_zero, add_zero]
    nlinarith [hmag_gt_one]

end Papers.arxiv_2510_21770
