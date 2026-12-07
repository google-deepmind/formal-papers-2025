module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.IteratedConvExpand

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Papers.arxiv_2503_02627.Cumulants

/-!
# Stationary Expectation and Schwartz Translation Identities

Formalizes Schwartz translation and Fourier shift identities, product-measure measurability of
stationary perturbed lattice linear statistics, and the exact stationary expectation lemma from
the stationary-lattice section of Gabriel Mastrilli, *Asymptotic fluctuations of smooth linear
statistics of
independently perturbed lattices*, `arXiv:2503.02627v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_02627.shiftSchwartz`: translation $x \mapsto f(x + v)$ on Schwartz space.
- `Papers.arxiv_2503_02627.aemeasurable_statLinearStat`: almost-everywhere measurability of
  $T_r^1$ for every scale $r \in \mathbb{R}$.
- `Papers.arxiv_2503_02627.integrable_norm_sq_of_hasLaw_uniformUnitCubeMeasure`: finite second
  moment of a uniform shift on $[-1/2, 1/2]^d$.
- `Papers.arxiv_2503_02627.lemma_exp_exp_stat`: exact stationary expectation
  $\mathbb{E}[T_r^1] = r^d \int_{\mathbb{R}^d} f(x)\,\mathrm{d}x$.

## Source correspondence

- `main.tex`:
  - Lemma 5.1, Eq. (42) (lines 830–845): `lemma_exp_exp_stat`.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Schwartz Translation, Fourier Shift Identities, and Shared Analytical Helpers -/

/-- Translate a Schwartz function $f$ by a vector $v$: $x \mapsto f(x + v)$. -/
noncomputable def shiftSchwartz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) (v : V) : 𝓢(V, ℝ) :=
  SchwartzMap.compCLMOfAntilipschitz ℝ
    (Function.HasTemperateGrowth.id.add (Function.HasTemperateGrowth.const v))
    (isometry_add_right v).antilipschitzWith f

/-- Definitional unfolding of `shiftSchwartz`. -/
theorem shiftSchwartz_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) (v : V) :
    shiftSchwartz f v = SchwartzMap.compCLMOfAntilipschitz ℝ
      (Function.HasTemperateGrowth.id.add (Function.HasTemperateGrowth.const v))
      (isometry_add_right v).antilipschitzWith f := by rfl

/-- Evaluation of `shiftSchwartz` at a point. -/
@[simp]
theorem shiftSchwartz_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) (v x : V) : shiftSchwartz f v x = f (x + v) := by
  rw [shiftSchwartz_def, SchwartzMap.compCLMOfAntilipschitz_apply]; rfl

/-- Fourier transform of a translated real-valued function under the paper's convention. -/
theorem fourierPaperReal_shift {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v k : EuclideanSpace ℝ (Fin d)) :
    fourierPaperReal (fun x ↦ f (x + v)) k =
      Complex.exp (-(2 * Real.pi * Complex.I * ⟪k, v⟫)) * fourierPaperReal f k := by
  rw [fourierPaperReal_def, fourierPaper_def, fourierPaperReal_def, fourierPaper_def,
    ← integral_const_mul]
  have hcov := integral_add_right_eq_self
    (fun y : EuclideanSpace ℝ (Fin d) ↦ (f y : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ⟪k, y - v⟫)) v (μ := volume)
  simp only [add_sub_cancel_right] at hcov
  rw [hcov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
    ← Complex.exp_neg]
  ring

/-- Fourier transform of `shiftSchwartz f v`. -/
theorem fourierPaperReal_shiftSchwartz {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (v k : EuclideanSpace ℝ (Fin d)) :
    fourierPaperReal (shiftSchwartz f v) k =
      Complex.exp (-(2 * Real.pi * Complex.I * ⟪k, v⟫)) * fourierPaperReal f k := by
  have heq : (shiftSchwartz f v : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ f (x + v) :=
    funext (shiftSchwartz_apply f v)
  rw [heq]; exact fourierPaperReal_shift f v k

/-- Conjugate Fourier transform of a dilated, shifted Schwartz function. -/
theorem conj_fourierPaperReal_dilate_shiftSchwartz {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {r : ℝ} (hr : 0 < r)
    (u y : EuclideanSpace ℝ (Fin d)) :
    starRingEnd ℂ (fourierPaperReal (dilateSchwartz (shiftSchwartz f (r⁻¹ • u)) hr.ne') y) =
      Complex.exp (2 * Real.pi * Complex.I * ⟪u, y⟫) *
        starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') y) := by
  rw [fourierPaperReal_dilateSchwartz _ hr, fourierPaperReal_shiftSchwartz,
    fourierPaperReal_dilateSchwartz _ hr, map_mul, map_mul, map_mul, map_pow,
    Complex.conj_ofReal, ← Complex.exp_conj]
  have hinner : ⟪r • y, r⁻¹ • u⟫ = ⟪u, y⟫ := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul, real_inner_comm]
  have hconj : starRingEnd ℂ (-(2 * Real.pi * Complex.I * (⟪r • y, r⁻¹ • u⟫ : ℂ))) =
      2 * Real.pi * Complex.I * (⟪u, y⟫ : ℂ) := by
    rw [hinner]; simp [map_ofNat]
  rw [hconj]; ring

private theorem integrable_fourierPaperReal_integrand {d : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (k : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ⟪k, x⟫)) volume := by
  refine g.integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((Complex.continuous_ofReal.comp g.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real,
      show (2 * Real.pi * Complex.I * (⟪k, x⟫ : ℂ)) =
        ((2 * Real.pi * ⟪k, x⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Linearity of `fourierPaperReal` under subtraction on Schwartz space. -/
theorem fourierPaperReal_sub {d : ℕ} (f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (k : EuclideanSpace ℝ (Fin d)) :
    fourierPaperReal (f₁ - f₂) k = fourierPaperReal f₁ k - fourierPaperReal f₂ k := by
  rw [fourierPaperReal_def, fourierPaper_def, fourierPaperReal_def, fourierPaper_def,
    fourierPaperReal_def, fourierPaper_def,
    ← integral_sub (integrable_fourierPaperReal_integrand f₁ k)
      (integrable_fourierPaperReal_integrand f₂ k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [sub_mul]

/-- Linearity of `fourierPaperReal` under addition on Schwartz space. -/
theorem fourierPaperReal_add {d : ℕ} (f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (k : EuclideanSpace ℝ (Fin d)) :
    fourierPaperReal (f₁ + f₂) k = fourierPaperReal f₁ k + fourierPaperReal f₂ k := by
  rw [fourierPaperReal_def, fourierPaper_def, fourierPaperReal_def, fourierPaper_def,
    fourierPaperReal_def, fourierPaper_def,
    ← integral_add (integrable_fourierPaperReal_integrand f₁ k)
      (integrable_fourierPaperReal_integrand f₂ k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [add_mul]

/-- Linearity of `fourierPaperReal` under real scalar multiplication on Schwartz space. -/
theorem fourierPaperReal_smul_real {d : ℕ} (c : ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (k : EuclideanSpace ℝ (Fin d)) :
    fourierPaperReal (c • f) k = (c : ℂ) * fourierPaperReal f k := by
  rw [fourierPaperReal_def, fourierPaper_def, fourierPaperReal_def, fourierPaper_def,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_assoc]

/-- Continuity of `perturbationCharFun` for any almost-everywhere measurable random vector. -/
theorem stat_continuous_perturbationCharFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) : Continuous (perturbationCharFun X P) := by
  have heq : perturbationCharFun X P = fun t ↦ charFun (P.map X) ((2 * Real.pi) • t) :=
    funext (perturbationCharFun_eq_charFun hX)
  rw [heq]; exact (continuous_charFun).comp (continuous_const_smul (2 * Real.pi))

/-- Integrability of $k \mapsto \|\mathcal{F}[f](k)\|^2 \|k\|^2$ for any Schwartz function $f$. -/
theorem stat_integrable_norm_sq_fourierPaperReal_mul_norm_sq {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2)
      volume := by
  rcases exists_pow_mul_norm_fourierPaperReal_schwartz_le f 2 with ⟨M₂, _, hM₂⟩
  refine ((integrable_fourierPaperReal_schwartz f).norm.mul_const M₂).mono'
    (((continuous_fourierPaperReal_schwartz f).norm.pow 2).mul
      (continuous_norm.pow 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2
          = ‖fourierPaperReal f k‖ * (‖k‖ ^ 2 * ‖fourierPaperReal f k‖) := by ring
        _ ≤ ‖fourierPaperReal f k‖ * M₂ := mul_le_mul_of_nonneg_left (hM₂ k) (norm_nonneg _))

/-- The top partition of `Finset.univ : Finset (Fin m)` ($m \ge 1$) has parts `{Finset.univ}`. -/
theorem finpartition_univ_parts_top_stat {m : ℕ} (hm : 1 ≤ m) :
    (⊤ : Finpartition (Finset.univ : Finset (Fin m))).parts = {Finset.univ} := by
  have hne : (Finset.univ : Finset (Fin m)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
    exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rcases Finset.subset_singleton_iff.mp
      (Finpartition.parts_top_subset (Finset.univ : Finset (Fin m))) with h0 | h1
  · obtain ⟨B, hB⟩ := (⊤ : Finpartition (Finset.univ : Finset (Fin m))).parts_nonempty hne
    simp [h0] at hB
  · exact h1

/-- The unique partition of `Finset.univ : Finset (Fin m)` ($m \ge 1$) with 1 part is `⊤`. -/
theorem finpartition_filter_card_one_stat {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
      fun Q ↦ Q.parts.card = 1) = {⊤} := by
  ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hc ↦ ?_,
    fun h ↦ h ▸ by rw [finpartition_univ_parts_top_stat hm, Finset.card_singleton]⟩
  obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hc
  have hsum := Q.sum_card_parts
  rw [hS, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin] at hsum
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hsum)
  ext T; rw [hS, hSuniv, finpartition_univ_parts_top_stat hm]

/-- Evaluation of `iteratedConv k g x` when `k = 1`. -/
theorem iteratedConv_eq_one_apply_stat {d k : ℕ} (hk : k = 1)
    (g : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedConv k g x = g ⟨0, hk ▸ Nat.zero_lt_one⟩ x := by
  subst hk; rw [iteratedConv_one]; rfl

/-! ### 2. Product-Measure Measurability and Uniform Shifted Series Bounds -/

/-- Uniform-in-shift upper bound on the expected absolute lattice sum
$\mathbb{E}[\sum_x |f(r^{-1}(x + u + \xi_x))|]$. -/
theorem lintegral_tsum_abs_shifted_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P) {r : ℝ} (hr : 0 < r) :
    ∃ M ≥ 0, ∀ u : EuclideanSpace ℝ (Fin d),
      (∫⁻ ω, ∑' x : Fin d → ℤ,
        ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + ξ x ω))| ∂P) ≤ ENNReal.ofReal M := by
  let g := dilateSchwartz f hr.ne'
  rcases uniform_tsum_inv_one_add_norm_pow_two_mul (d := d) with ⟨C_u, hC_u0, hC_u⟩
  let S₀ := SchwartzMap.seminorm ℝ 0 0 g
  let S₂ := SchwartzMap.seminorm ℝ (2 * d) 0 g
  let B := S₀ + S₂
  have hB0 : 0 ≤ B := add_nonneg (apply_nonneg _ g) (apply_nonneg _ g)
  have hg_le : ∀ z : EuclideanSpace ℝ (Fin d), |g z| ≤ B * (1 + ‖z‖ ^ (2 * d))⁻¹ := fun z ↦ by
    have h0 : |g z| ≤ S₀ := by
      simpa [S₀, Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 0 0 g z
    have h2 : ‖z‖ ^ (2 * d) * |g z| ≤ S₂ := by
      simpa [S₂, Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ (2 * d) 0 g z
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith [mul_nonneg (pow_nonneg (norm_nonneg z) (2 * d)) (abs_nonneg (g z))]
  refine ⟨B * C_u, mul_nonneg hB0 hC_u0, fun u ↦ ?_⟩
  have hmeas : ∀ x : Fin d → ℤ, AEMeasurable (fun ω ↦
      ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + ξ x ω))|) P := fun x ↦
    ((continuous_abs.comp (f.continuous.comp (continuous_const_smul r⁻¹ |>.comp
      (continuous_const.add continuous_id)))).measurable.ennreal_ofReal).comp_aemeasurable
      (hξ_id x).aemeasurable_fst
  rw [lintegral_tsum hmeas]
  have hid_eq : ∀ x : Fin d → ℤ,
      (∫⁻ ω, ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + ξ x ω))| ∂P) =
      ∫⁻ ω, ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + ξ 0 ω))| ∂P := fun x ↦ by
    let φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun v ↦ ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + v))|
    have hφ_m : Measurable φ :=
      (continuous_abs.comp (f.continuous.comp (continuous_const_smul r⁻¹ |>.comp
        (continuous_const.add continuous_id)))).measurable.ennreal_ofReal
    have h1 := (HasLaw.mk (hξ_id x).aemeasurable_fst rfl).lintegral_comp hφ_m.aemeasurable
    have h2 := (HasLaw.mk (hξ_id 0).aemeasurable_fst rfl).lintegral_comp hφ_m.aemeasurable
    rw [h1, h2, (hξ_id x).map_eq]
  simp_rw [hid_eq]
  have hmeas0 : ∀ x : Fin d → ℤ, AEMeasurable (fun ω ↦
      ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + ξ 0 ω))|) P := fun x ↦
    ((continuous_abs.comp (f.continuous.comp (continuous_const_smul r⁻¹ |>.comp
      (continuous_const.add continuous_id)))).measurable.ennreal_ofReal).comp_aemeasurable
      (hξ_id 0).aemeasurable_fst
  rw [← lintegral_tsum hmeas0]
  calc ∫⁻ ω, ∑' x : Fin d → ℤ, ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + ξ 0 ω))| ∂P
      ≤ ∫⁻ _ω, ENNReal.ofReal (B * C_u) ∂P := lintegral_mono fun ω ↦ by
        rcases hC_u (u + ξ 0 ω) with ⟨hsum_u, hle_u⟩
        have hpt : ∀ x : Fin d → ℤ, |f (r⁻¹ • (intLatticeVec x + u + ξ 0 ω))| ≤
            B * (1 + ‖intLatticeVec x + (u + ξ 0 ω)‖ ^ (2 * d))⁻¹ := fun x ↦ by
          have := hg_le (intLatticeVec x + (u + ξ 0 ω))
          simpa only [g, dilateSchwartz_apply, add_assoc] using this
        have hsum_f : Summable fun x : Fin d → ℤ ↦ |f (r⁻¹ • (intLatticeVec x + u + ξ 0 ω))| :=
          (hsum_u.mul_left B).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsum_f]
        exact ENNReal.ofReal_le_ofReal ((hsum_f.tsum_le_tsum hpt (hsum_u.mul_left B)).trans
          (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hle_u hB0))
    _ = ENNReal.ofReal (B * C_u) := by simp

/-- Almost-everywhere strong measurability of the shifted lattice sum on the pushforward law of
the perturbation field $\Xi = (\xi_x)_x$. -/
theorem aestronglyMeasurable_shifted_tsum_map {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P) {r : ℝ} (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin d)) :
    let Ξ : Ω → ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) := fun ω x ↦ ξ x ω
    AEStronglyMeasurable
      (fun η : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) ↦
        ∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + u + η x))) (P.map Ξ) := by
  intro Ξ
  have hΞ_meas : AEMeasurable Ξ P := aemeasurable_pi_iff.2 fun x ↦ (hξ_id x).aemeasurable_fst
  have hΞ_law : HasLaw Ξ (P.map Ξ) P := ⟨hΞ_meas, rfl⟩
  have hterm_m : ∀ x : Fin d → ℤ, Measurable (fun η : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + η x))|) := fun x ↦
    (continuous_abs.comp (f.continuous.comp (continuous_const_smul r⁻¹ |>.comp
      (continuous_const.add (continuous_apply x))))).measurable.ennreal_ofReal
  have hlint : (∫⁻ η, ∑' x : Fin d → ℤ,
      ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + η x))| ∂(P.map Ξ)) < ⊤ := by
    rcases lintegral_tsum_abs_shifted_le f hξ_id hr with ⟨M, _, hM⟩
    rw [← hΞ_law.lintegral_comp (Measurable.tsum hterm_m).aemeasurable]
    exact (hM u).trans_lt ENNReal.ofReal_lt_top
  have hae_sum : ∀ᵐ η ∂(P.map Ξ),
      Summable fun x : Fin d → ℤ ↦ |f (r⁻¹ • (intLatticeVec x + u + η x))| := by
    filter_upwards [ae_lt_top (Measurable.tsum hterm_m) hlint.ne] with η hη
    exact ENNReal.summable_toReal hη.ne |>.congr fun x ↦ ENNReal.toReal_ofReal (abs_nonneg _)
  refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset (Fin d → ℤ)))
    (f := fun S η ↦ ∑ x ∈ S, f (r⁻¹ • (intLatticeVec x + u + η x)))
    (fun S ↦ Finset.aestronglyMeasurable_fun_sum S fun x _ ↦
      (f.continuous.comp (continuous_const_smul r⁻¹ |>.comp
        (continuous_const.add (continuous_apply x)))).aestronglyMeasurable) ?_
  filter_upwards [hae_sum] with η hη
  exact (Summable.of_abs hη).hasSum

/-- Almost-everywhere absolute summability and strong measurability of the stationary linear
statistic on the product law $(P \circ U^{-1}) \otimes (P \circ \Xi^{-1})$. -/
theorem ae_summable_and_aestronglyMeasurable_prod_stat {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hU_meas : AEMeasurable U P)
    {r : ℝ} (hr : 0 < r) :
    let Ξ : Ω → ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) := fun ω x ↦ ξ x ω
    let μ := (P.map U).prod (P.map Ξ)
    (∀ᵐ p ∂μ, Summable fun x : Fin d → ℤ ↦ |f (r⁻¹ • (intLatticeVec x + p.1 + p.2 x))|) ∧
    AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) ↦
        ∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + p.1 + p.2 x))) μ := by
  intro Ξ μ
  have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU_meas).mpr
    inferInstance
  have hΞ_meas : AEMeasurable Ξ P := aemeasurable_pi_iff.2 fun x ↦ (hξ_id x).aemeasurable_fst
  have : IsProbabilityMeasure (P.map Ξ) := (Measure.isProbabilityMeasure_map_iff hΞ_meas).mpr
    inferInstance
  have hΞ_law : HasLaw Ξ (P.map Ξ) P := ⟨hΞ_meas, rfl⟩
  rcases lintegral_tsum_abs_shifted_le f hξ_id hr with ⟨M, _, hM⟩
  have hterm_cont : ∀ x : Fin d → ℤ,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) ↦
        f (r⁻¹ • (intLatticeVec x + p.1 + p.2 x))) := fun x ↦
    f.continuous.comp ((continuous_const_smul r⁻¹).comp
      (((continuous_const (y := intLatticeVec x)).add continuous_fst).add
        ((continuous_apply x).comp continuous_snd)))
  have hterm_m : ∀ x : Fin d → ℤ,
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) ↦
        ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + p.1 + p.2 x))|) := fun x ↦
    (continuous_abs.comp (hterm_cont x)).measurable.ennreal_ofReal
  have hlint_lt : (∫⁻ p, ∑' x : Fin d → ℤ,
      ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + p.1 + p.2 x))| ∂μ) < ⊤ := by
    rw [lintegral_prod _ (Measurable.tsum hterm_m).aemeasurable]
    have hinner : ∀ u : EuclideanSpace ℝ (Fin d),
        (∫⁻ η, ∑' x : Fin d → ℤ,
          ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + η x))| ∂(P.map Ξ)) ≤
        ENNReal.ofReal M := fun u ↦ by
      have hm_u : Measurable (fun η : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) ↦
          ∑' x : Fin d → ℤ, ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + η x))|) :=
        Measurable.tsum fun x ↦
          (continuous_abs.comp (f.continuous.comp ((continuous_const_smul r⁻¹).comp
            ((continuous_const (y := intLatticeVec x + u)).add
              (continuous_apply x))))).measurable.ennreal_ofReal
      rw [← hΞ_law.lintegral_comp hm_u.aemeasurable]
      exact hM u
    calc ∫⁻ u, ∫⁻ η, ∑' x : Fin d → ℤ,
            ENNReal.ofReal |f (r⁻¹ • (intLatticeVec x + u + η x))| ∂(P.map Ξ) ∂(P.map U)
        ≤ ∫⁻ _u, ENNReal.ofReal M ∂(P.map U) := lintegral_mono hinner
      _ = ENNReal.ofReal M := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_sum : ∀ᵐ p ∂μ,
      Summable fun x : Fin d → ℤ ↦ |f (r⁻¹ • (intLatticeVec x + p.1 + p.2 x))| := by
    filter_upwards [ae_lt_top (Measurable.tsum hterm_m) hlint_lt.ne] with p hp
    exact ENNReal.summable_toReal hp.ne |>.congr fun x ↦ ENNReal.toReal_ofReal (abs_nonneg _)
  refine ⟨hae_sum, aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset (Fin d → ℤ)))
    (fun F ↦ Finset.aestronglyMeasurable_fun_sum F fun x _ ↦
      (hterm_cont x).aestronglyMeasurable) (hae_sum.mono fun p hp ↦ (Summable.of_abs hp).hasSum)⟩

/-- Almost-everywhere measurability of $T_r^1$ for every scale $r \in \mathbb{R}$ and any
measurable shift $U$ independent of $\xi$. -/
theorem aemeasurable_statLinearStat {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hU_meas : AEMeasurable U P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P) (r : ℝ) :
    AEMeasurable (statLinearStat f ξ U r) P := by
  have hpos : ∀ (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {s : ℝ}, 0 < s →
      AEMeasurable (statLinearStat g ξ U s) P := fun g {s} hs ↦ by
    let Ξ : Ω → ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) := fun ω x ↦ ξ x ω
    have hΞ_law : HasLaw Ξ (P.map Ξ) P :=
      ⟨aemeasurable_pi_iff.2 fun x ↦ (hξ_id x).aemeasurable_fst, rfl⟩
    have hU_law : HasLaw U (P.map U) P := ⟨hU_meas, rfl⟩
    have hpair : HasLaw (fun ω ↦ (U ω, Ξ ω)) ((P.map U).prod (P.map Ξ)) P :=
      (indepFun_iff_hasLaw_prodMk_prod hU_law hΞ_law).mp hU_indep
    have hasm := (ae_summable_and_aestronglyMeasurable_prod_stat g hξ_id hU_meas hs).2
    let φ' := hpair.aemeasurable.mk _
    have hqmp : QuasiMeasurePreserving φ' P ((P.map U).prod (P.map Ξ)) :=
      ⟨hpair.aemeasurable.measurable_mk.aemeasurable,
        ((Measure.map_congr hpair.aemeasurable.ae_eq_mk.symm).trans
          hpair.map_eq).absolutelyContinuous⟩
    have hcomp : AEStronglyMeasurable
        ((fun p : EuclideanSpace ℝ (Fin d) × ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) ↦
          ∑' x : Fin d → ℤ, g (s⁻¹ • (intLatticeVec x + p.1 + p.2 x))) ∘
          fun ω ↦ (U ω, Ξ ω)) P :=
      (hasm.comp_quasiMeasurePreserving hqmp).congr
        (hpair.aemeasurable.ae_eq_mk.mono fun ω h ↦ by
          dsimp only [Function.comp_apply, φ']; rw [← h])
    have heq : statLinearStat g ξ U s =
        (fun p : EuclideanSpace ℝ (Fin d) × ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) ↦
          ∑' x : Fin d → ℤ, g (s⁻¹ • (intLatticeVec x + p.1 + p.2 x))) ∘
          fun ω ↦ (U ω, Ξ ω) :=
      funext fun ω ↦ statLinearStat_def g ξ U s ω
    rw [heq]; exact hcomp.aemeasurable
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [show statLinearStat f ξ U r =
        statLinearStat (dilateSchwartz f (by norm_num : (-1 : ℝ) ≠ 0)) ξ U (-r) by
      ext ω; simp only [statLinearStat_def]; refine tsum_congr fun x ↦ ?_
      simp only [dilateSchwartz_apply, smul_smul]
      rw [show (-1 : ℝ)⁻¹ * (-r)⁻¹ = r⁻¹ by rw [inv_neg, inv_one, inv_neg, neg_mul_neg, one_mul]]]
    exact hpos _ (neg_pos.mpr hr)
  · rw [show statLinearStat f ξ U 0 = fun _ ↦ ∑' _ : Fin d → ℤ, f 0 by
      ext ω; simp [statLinearStat_def]]
    exact measurable_const.aemeasurable
  · exact hpos f hr

/-- Any random vector with law `uniformUnitCubeMeasure d` has finite second moment. -/
theorem integrable_norm_sq_of_hasLaw_uniformUnitCubeMeasure {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU : HasLaw U (uniformUnitCubeMeasure d) P) :
    Integrable (fun ω ↦ ‖U ω‖ ^ 2) P := by
  have hae : ∀ᵐ ω ∂P, U ω ∈ unitCube d := by
    have hmem : ∀ᵐ u ∂(uniformUnitCubeMeasure d), u ∈ unitCube d := by
      rw [uniformUnitCubeMeasure_def]
      exact ae_restrict_mem (measurableSet_unitCube d)
    exact ae_of_ae_map hU.aemeasurable (by rwa [hU.map_eq])
  refine Integrable.of_bound ((continuous_norm.pow 2).aestronglyMeasurable.comp_aemeasurable
    hU.aemeasurable) ((Real.sqrt d / 2) ^ 2) ?_
  filter_upwards [hae] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_mem_unitCube hω) 2

/-! ### 3. Exact Stationary Expectation -/

/-- Poisson-summation Fourier expansion for the expectation of a shifted non-stationary linear
statistic $\mathbb{E}[T_r^0(f(\cdot + r^{-1} u))]$. -/
theorem integral_nonStatLinearStat_shiftSchwartz_complex {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {r : ℝ} (hr : 0 < r) (u : EuclideanSpace ℝ (Fin d)) :
    ((∫ ω, nonStatLinearStat (shiftSchwartz f (r⁻¹ • u)) ξ r ω ∂P : ℝ) : ℂ) =
      (r ^ d : ℂ) * ∑' x : Fin d → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ⟪u, intLatticeVec x⟫) *
          starRingEnd ℂ (fourierPaperReal f (r • intLatticeVec x)) *
          perturbationCharFun (ξ 0) P (intLatticeVec x) := by
  have h1 := diagCumulant_nonStatLinearStat_eq_tsum (le_refl 1)
    (shiftSchwartz f (r⁻¹ • u)) hξ_indep hξ_id hr
  rw [diagCumulant_one, Finset.Icc_self, Finset.sum_singleton,
    finpartition_filter_card_one_stat (le_refl 1), Finset.sum_singleton] at h1
  have hc1 : (-1 : ℂ) ^ (1 - 1) * ((1 - 1).factorial : ℂ) = 1 := by norm_num
  have hparts_top := finpartition_univ_parts_top_stat (le_refl 1)
  have hcard1 : (⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts.card = 1 := by
    rw [hparts_top, Finset.card_singleton]
  rw [hc1, one_mul] at h1
  rw [h1, ← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [iteratedConv_eq_one_apply_stat hcard1]
  have hcard_mem : ∀ b ∈ (⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts, b.card = 1 :=
    fun b hb ↦ by rw [hparts_top, Finset.mem_singleton] at hb; simp [hb]
  rw [hcard_mem _ ((⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts.equivFin.symm _).2]
  have hdil : (fun z ↦ shiftSchwartz f (r⁻¹ • u) (r⁻¹ • z) ^ 1) =
      (dilateSchwartz (shiftSchwartz f (r⁻¹ • u)) hr.ne' : EuclideanSpace ℝ (Fin d) → ℝ) :=
    funext fun z ↦ by simp [dilateSchwartz_apply]
  rw [hdil, conj_fourierPaperReal_dilate_shiftSchwartz f hr u (intLatticeVec x),
    fourierPaperReal_dilateSchwartz f hr (intLatticeVec x), map_mul, map_pow,
    Complex.conj_ofReal]
  ring

/-- Exact stationary expectation: for any
Schwartz test function $f \in \mathcal{S}(\mathbb{R}^d)$, i.i.d. perturbations
$(\xi_x)_{x \in \mathbb{Z}^d}$, and a uniform shift $U \sim \mathrm{Unif}([-1/2, 1/2]^d)$
independent of $\xi$, $\mathbb{E}[T_r^1] = r^d \int_{\mathbb{R}^d} f(x)\,\mathrm{d}x$ for every
$r > 0$. -/
theorem lemma_exp_exp_stat {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU_law : HasLaw U (uniformUnitCubeMeasure d) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {r : ℝ} (hr : 0 < r) :
    ∫ ω, statLinearStat f ξ U r ω ∂P = r ^ d * ∫ x, f x := by
  let Ξ : Ω → ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) := fun ω x ↦ ξ x ω
  have hΞ_meas : AEMeasurable Ξ P := aemeasurable_pi_iff.2 fun x ↦ (hξ_id x).aemeasurable_fst
  have : IsProbabilityMeasure (P.map Ξ) := (Measure.isProbabilityMeasure_map_iff hΞ_meas).mpr
    inferInstance
  have hΞ_law : HasLaw Ξ (P.map Ξ) P := ⟨hΞ_meas, rfl⟩
  have hpair : HasLaw (fun ω ↦ (U ω, Ξ ω)) ((uniformUnitCubeMeasure d).prod (P.map Ξ)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hU_law hΞ_law).mp hU_indep
  let F : EuclideanSpace ℝ (Fin d) × ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ ∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + p.1 + p.2 x))
  have hF_asm : AEStronglyMeasurable F ((uniformUnitCubeMeasure d).prod (P.map Ξ)) := by
    rw [← hU_law.map_eq]
    exact (ae_summable_and_aestronglyMeasurable_prod_stat f hξ_id hU_law.aemeasurable hr).2
  have hF_int : Integrable F ((uniformUnitCubeMeasure d).prod (P.map Ξ)) := by
    have hcomp_int : Integrable (F ∘ fun ω ↦ (U ω, Ξ ω)) P := by
      simpa [F, Function.comp_def, statLinearStat_def] using
        integrable_pow_statLinearStat f hξ_indep hξ_id hU_law hU_indep hr 1
    rw [← hpair.map_eq]
    exact (integrable_map_measure (hpair.map_eq ▸ hF_asm) hpair.aemeasurable).mpr hcomp_int
  have hstat_eq : (∫ ω, statLinearStat f ξ U r ω ∂P) =
      ∫ u, (∫ ω, nonStatLinearStat (shiftSchwartz f (r⁻¹ • u)) ξ r ω ∂P)
        ∂(uniformUnitCubeMeasure d) := by
    rw [show statLinearStat f ξ U r = F ∘ fun ω ↦ (U ω, Ξ ω) from
      funext fun ω ↦ statLinearStat_def f ξ U r ω]
    rw [hpair.integral_comp hF_asm, integral_prod F hF_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hFu_asm : AEStronglyMeasurable (fun η ↦ F (u, η)) (P.map Ξ) :=
      aestronglyMeasurable_shifted_tsum_map f hξ_id hr u
    dsimp only
    rw [← hΞ_law.integral_comp hFu_asm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, F, Ξ]
    rw [nonStatLinearStat_def]
    refine tsum_congr fun x ↦ ?_
    rw [shiftSchwartz_apply, smul_add, smul_add, smul_add]; congr 1; abel
  apply Complex.ofReal_injective
  rw [hstat_eq, ← integral_complex_ofReal]
  simp_rw [integral_nonStatLinearStat_shiftSchwartz_complex f hξ_indep hξ_id hr]
  rw [integral_const_mul]
  let G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ := fun x u ↦
    Complex.exp (2 * Real.pi * Complex.I * ⟪u, intLatticeVec x⟫) *
      starRingEnd ℂ (fourierPaperReal f (r • intLatticeVec x)) *
      perturbationCharFun (ξ 0) P (intLatticeVec x)
  have hG_norm : ∀ x u, ‖G x u‖ ≤ ‖fourierPaperReal f (r • intLatticeVec x)‖ := fun x u ↦ by
    dsimp only [G]
    rw [norm_mul, norm_mul, RCLike.norm_conj,
      show 2 * Real.pi * Complex.I * (⟪u, intLatticeVec x⟫ : ℂ) =
        ((2 * Real.pi * ⟪u, intLatticeVec x⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_perturbationCharFun_le (ξ 0) P _)
  have hG_int : ∀ x, Integrable (G x) (uniformUnitCubeMeasure d) := fun x ↦
    Integrable.of_bound
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
        continuous_const |>.mul continuous_const).aestronglyMeasurable
      ‖fourierPaperReal f (r • intLatticeVec x)‖ (Filter.Eventually.of_forall (hG_norm x))
  have hF_sum : Summable (fun x : Fin d → ℤ ↦ ‖fourierPaperReal f (r • intLatticeVec x)‖) := by
    rcases lemma_tail_of_norm_le_one (le_refl 1) (fun _ : Fin 1 ↦ f) zero_lt_one with ⟨_, _, htail⟩
    have hnz := (htail hr (φ := fun _ ↦ 1) (fun _ ↦ by simp)).1
    have hnz' : Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦
        ‖fourierPaperReal f (r • intLatticeVec x.1)‖) := by
      have heq : ∀ x : {x : Fin d → ℤ // x ≠ 0},
          ‖iteratedConv 1 (fun _ y ↦
            starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') y) * 1)
            (intLatticeVec x.1)‖ =
            r ^ d * ‖fourierPaperReal f (r • intLatticeVec x.1)‖ := fun x ↦ by
        rw [iteratedConv_one, mul_one, RCLike.norm_conj, fourierPaperReal_dilateSchwartz f hr,
          norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact ((hnz.congr heq).mul_left ((r ^ d)⁻¹)).congr fun x ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hr.ne'), one_mul]
    have hind : Summable (({0} : Set (Fin d → ℤ))ᶜ.indicator fun x ↦
        ‖fourierPaperReal f (r • intLatticeVec x)‖) :=
      summable_subtype_iff_indicator.mp hnz'
    exact (hind.add (hasSum_ite_eq (0 : Fin d → ℤ)
        ‖fourierPaperReal f (r • intLatticeVec 0)‖).summable).congr fun x ↦ by
      by_cases hx : x = 0 <;> simp [Set.indicator, hx]
  have hG_sum : Summable (fun x : Fin d → ℤ ↦ ∫ u, ‖G x u‖ ∂(uniformUnitCubeMeasure d)) :=
    hF_sum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun x ↦ by
      calc ∫ u, ‖G x u‖ ∂(uniformUnitCubeMeasure d)
          ≤ ∫ _u, ‖fourierPaperReal f (r • intLatticeVec x)‖ ∂(uniformUnitCubeMeasure d) :=
            integral_mono (hG_int x).norm (integrable_const _) (hG_norm x)
        _ = ‖fourierPaperReal f (r • intLatticeVec x)‖ := by simp
  rw [← integral_tsum_of_summable_integral_norm hG_int hG_sum]
  have hterm : ∀ x : Fin d → ℤ, (∫ u, G x u ∂(uniformUnitCubeMeasure d)) =
      if x = 0 then ((∫ z, f z : ℝ) : ℂ) else 0 := fun x ↦ by
    have hpull : (∫ u, G x u ∂(uniformUnitCubeMeasure d)) =
        (∫ u, Complex.exp (2 * Real.pi * Complex.I * ⟪u, intLatticeVec x⟫)
          ∂(uniformUnitCubeMeasure d)) *
        (starRingEnd ℂ (fourierPaperReal f (r • intLatticeVec x)) *
          perturbationCharFun (ξ 0) P (intLatticeVec x)) := by
      simp_rw [G, mul_assoc]; exact integral_mul_const _ _
    rw [hpull, integral_unitCube_exp_intLatticeVec x]
    split_ifs with hx
    · subst hx
      rw [one_mul, intLatticeVec_zero, smul_zero, fourierPaperReal_zero,
        perturbationCharFun_zero, mul_one, integral_complex_ofReal, Complex.conj_ofReal]
    · rw [zero_mul]
  simp_rw [hterm]
  rw [tsum_ite_eq, Complex.ofReal_mul, Complex.ofReal_pow]

end Papers.arxiv_2503_02627
